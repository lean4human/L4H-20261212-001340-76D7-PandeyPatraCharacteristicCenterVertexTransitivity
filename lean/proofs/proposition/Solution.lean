import Target

private def next (v : Fin 9) : Fin 9 :=
  if v.val < 3 then ⟨(v.val + 1) % 3, by omega⟩
  else ⟨3 + (v.val - 3 + 1) % 6, by omega⟩

private def prev (v : Fin 9) : Fin 9 :=
  if v.val < 3 then ⟨(v.val + 2) % 3, by omega⟩
  else ⟨3 + (v.val - 3 + 5) % 6, by omega⟩

private def adjacency (v u : Fin 9) : Prop := u ≠ v ∧ u ≠ next v ∧ u ≠ prev v

private instance (v u : Fin 9) : Decidable (adjacency v u) := by
  unfold adjacency
  infer_instance

private def G : SimpleGraph (Fin 9) where
  Adj := adjacency
  symm := ⟨by
    intro x y
    fin_cases x <;> fin_cases y <;> decide⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance graphAdj : DecidableRel G.Adj := fun v u => inferInstanceAs (Decidable (adjacency v u))

private def lap [DecidableRel G.Adj] (x : Fin 9 → ℝ) (v : Fin 9) : ℝ :=
  ∑ u : Fin 9, if G.Adj v u then x v - x u else 0

private theorem lap_formula [inst : DecidableRel G.Adj] (x : Fin 9 → ℝ) (v : Fin 9) :
    lap x v = 7 * x v + x (next v) + x (prev v) - ∑ u : Fin 9, x u := by
  have hi : inst = graphAdj := by
    funext a b
    exact Subsingleton.elim _ _
  subst inst
  fin_cases v <;>
    simp [lap, Fin.sum_univ_succ, G, adjacency, next, prev] <;>
    ring

private theorem lap_total [DecidableRel G.Adj] (x : Fin 9 → ℝ) :
    ∑ v : Fin 9, lap x v = 0 := by
  simp_rw [lap_formula]
  simp [Fin.sum_univ_succ, next, prev]
  ring

private def direction (v : Fin 9) : ℝ :=
  if v.val < 3 then 0 else if v.val % 2 = 1 then 1 else -1

private theorem direction_eigen [DecidableRel G.Adj] (v : Fin 9) :
    lap direction v = 5 * direction v := by
  rw [lap_formula]
  fin_cases v <;> norm_num [Fin.sum_univ_succ, direction, next, prev]

private theorem minimum_positive_eigenvalue [DecidableRel G.Adj]
    (c : ℝ) (y : Fin 9 → ℝ) (hc : 0 < c)
    (hne : ∃ v, y v ≠ 0) (heig : ∀ v, lap y v = c * y v) : 5 ≤ c := by
  have htotal : c * ∑ v, y v = 0 := by
    rw [Finset.mul_sum]
    simp_rw [← heig]
    exact lap_total y
  have hz : ∑ v, y v = 0 := (mul_eq_zero.mp htotal).resolve_left hc.ne'
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun v => |y v|) (by simp)
  obtain ⟨u, hu⟩ := hne
  have hvpos : 0 < |y v| :=
    lt_of_lt_of_le (abs_pos.mpr hu) (hv u (Finset.mem_univ _))
  have hvalue := heig v
  rw [lap_formula, hz, sub_zero] at hvalue
  have hm : (c - 7) * y v = y (next v) + y (prev v) := by linarith
  have hb : |(c - 7) * y v| ≤ 2 * |y v| := by
    rw [hm]
    calc
      _ ≤ |y (next v)| + |y (prev v)| := abs_add_le _ _
      _ ≤ 2 * |y v| := by
        linarith [hv (next v) (Finset.mem_univ _), hv (prev v) (Finset.mem_univ _)]
  rw [abs_mul] at hb
  have htwo := le_of_mul_le_mul_right hb hvpos
  linarith [(abs_le.mp htwo).1]

private theorem graph_connected : G.Connected := by
  have hstep (u v : Fin 9) :
      u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
    fin_cases u <;> fin_cases v <;> decide
  refine SimpleGraph.Connected.mk ?_
  intro u v
  rcases hstep u v with rfl | huv | ⟨w,huw,hwv⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons huv .nil⟩
  · exact ⟨.cons huw (.cons hwv .nil)⟩

private def hasAdjacentNonneighbors (v : Fin 9) : Prop :=
  ∃ a b : Fin 9, a ≠ v ∧ b ≠ v ∧ ¬ G.Adj v a ∧ ¬ G.Adj v b ∧ G.Adj a b

private theorem graph_separates (σ : SimpleGraph.Iso G G) (hσ : σ 0 = 3) : False := by
  have hzero : ¬ hasAdjacentNonneighbors 0 := by
    unfold hasAdjacentNonneighbors
    decide
  have hthree : hasAdjacentNonneighbors 3 := by
    refine ⟨4, 8, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  obtain ⟨a, b, ha, hb, hna, hnb, hab⟩ := hthree
  apply hzero
  have hi : σ.symm 3 = 0 := by rw [← hσ]; exact σ.symm_apply_apply _
  refine ⟨σ.symm a, σ.symm b, ?_, ?_, ?_, ?_, σ.symm.map_adj_iff.mpr hab⟩
  · rw [← hi]
    exact fun h => ha (σ.symm.injective h)
  · rw [← hi]
    exact fun h => hb (σ.symm.injective h)
  · rw [← hi, σ.symm.map_adj_iff]
    exact hna
  · rw [← hi, σ.symm.map_adj_iff]
    exact hnb

private theorem direction_has_witness (v : Fin 9) :
    ∃ u : Fin 9, G.Adj v u ∧
      ((direction v = 0 ∧ direction u ≠ 0) ∨ direction v * direction u < 0) := by
  fin_cases v
  · exact ⟨3, by decide, Or.inl ⟨by norm_num [direction], by norm_num [direction]⟩⟩
  · exact ⟨3, by decide, Or.inl ⟨by norm_num [direction], by norm_num [direction]⟩⟩
  · exact ⟨3, by decide, Or.inl ⟨by norm_num [direction], by norm_num [direction]⟩⟩
  · exact ⟨6, by decide, Or.inr (by norm_num [direction])⟩
  · exact ⟨7, by decide, Or.inr (by norm_num [direction])⟩
  · exact ⟨8, by decide, Or.inr (by norm_num [direction])⟩
  · exact ⟨3, by decide, Or.inr (by norm_num [direction])⟩
  · exact ⟨4, by decide, Or.inr (by norm_num [direction])⟩
  · exact ⟨5, by decide, Or.inr (by norm_num [direction])⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hall := h 9 G (by decide) graph_connected (by
    intro v
    refine ⟨direction, ⟨5, by norm_num, ⟨⟨3, by norm_num [direction]⟩, ?_⟩, ?_⟩,
      direction_has_witness v⟩
    · exact @direction_eigen (fun _ _ => Classical.propDecidable _)
    · intro other y hpos hy
      exact @minimum_positive_eigenvalue (fun _ _ => Classical.propDecidable _)
        other y hpos hy.1 hy.2)
  obtain ⟨σ, hσ⟩ := hall 0 3
  exact graph_separates σ hσ
