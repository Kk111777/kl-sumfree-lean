import SumFree.Interfaces

/-! A genuine jump of order n forces many jumps of the same order. -/
noncomputable section
open Finset
open scoped Classical
namespace KLS

variable {D H : ℕ} {f J : 𝕋 → ℝ}

/-- If b is a unit modulo the order of x, lift x along multiplication by b
without changing its order. This also covers the point of order one. -/
private lemma unit_preimage {x : 𝕋} {n b : ℕ} (hx : addOrderOf x = n)
    (hb : b.Coprime n) : ∃ z : 𝕋, addOrderOf z = n ∧ b • z = x := by
  have hc : b.Coprime (addOrderOf x) := by rwa [hx]
  obtain ⟨m, hm⟩ := exists_nsmul_eq_self_of_coprime hc
  have he : b • (m • x) = x := by rwa [smul_comm b m]
  have hd := addOrderOf_smul_dvd (x := m • x) b
  rw [he] at hd
  exact ⟨m • x, (Nat.dvd_antisymm (addOrderOf_smul_dvd m) hd).trans hx, he⟩

/-- In each residue class modulo D, choose one numerator b. A b-preimage
of x then embeds the entire class into the true jumps of order n. -/
private lemma residue_bound (hf : Steps D H f J) {n : ℕ} (hn : 0 < n)
    {x : 𝕋} (hx : addOrderOf x = n) (hj : J x ≠ 0) (r : ℕ) :
    (((range n).filter fun a => a.Coprime n).filter fun a => a % D = r).card ≤
      ((reduced n).filter fun z => J z ≠ 0).card := by
  let S := ((range n).filter fun a => a.Coprime n).filter fun a => a % D = r
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h | ⟨b, hb⟩
  · simp [h]
  obtain ⟨hb, hbr⟩ := mem_filter.mp hb
  have hbn := (mem_filter.mp hb).2
  obtain ⟨z, hz, he⟩ := unit_preimage hx hbn
  apply card_le_card_of_injOn (fun a : ℕ => a • z)
  · intro a ha
    obtain ⟨ha, har⟩ := mem_filter.mp ha
    have hca : (addOrderOf z).Coprime a := by rw [hz]; exact (mem_filter.mp ha).2.symm
    have hcb : (addOrderOf z).Coprime b := by rwa [hz, Nat.coprime_comm]
    refine mem_filter.mpr ⟨(mem_reduced hn).mpr ?_, ?_⟩
    · exact hca.addOrderOf_nsmul.trans hz
    · rw [hf.compatible z a b hca hcb (har.trans hbr.symm), he]
      exact hj
  · intro a ha c hc hac
    have hm : a ≡ c [MOD addOrderOf z] := nsmul_eq_nsmul_iff_modEq.mp hac
    rw [hz] at hm
    exact hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hc).1).1)

private lemma denominator_bound (hD : 0 < D) (hf : Steps D H f J)
    {n : ℕ} (hn : 0 < n) {x : 𝕋} (hx : addOrderOf x = n) (hj : J x ≠ 0) :
    (reduced n).card ≤ D * ((reduced n).filter fun z => J z ≠ 0).card := by
  let U := (range n).filter fun a => a.Coprime n
  have hm : Set.MapsTo (fun a : ℕ => a % D) (↑U) (↑(range D)) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hD)
  calc
    (reduced n).card ≤ U.card := card_image_le
    _ = ∑ r ∈ range D, (U.filter fun a => a % D = r).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _r ∈ range D, ((reduced n).filter fun z => J z ≠ 0).card :=
      sum_le_sum fun r _ => residue_bound hf hn hx hj r
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- Enlarge the jump set to all reduced fractions with a denominator that
occurs. The enlargement factor is at most D, independent of the function. -/
theorem jump_centers (hD : 0 < D) (hf : Steps D H f J) (hne : ∃ x, J x ≠ 0) :
    ∃ s : Finset ℕ, (∀ n ∈ s, 0 < n) ∧ (centers s).Nonempty ∧
      (∀ x, J x ≠ 0 → x ∈ centers s) ∧
      (centers s).card ≤ D * ((centers s).filter fun x => J x ≠ 0).card := by
  obtain ⟨m, hm, hk⟩ := hf.bounded
  let s := ((tor m).filter fun x => J x ≠ 0).image addOrderOf
  have hs : ∀ n ∈ s, 0 < n := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact Nat.pos_of_dvd_of_pos
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((mem_tor hm).mp (mem_filter.mp hx).1)) hm
  have hall : ∀ x, J x ≠ 0 → x ∈ centers s := by
    intro x hx
    exact (mem_centers hs).mpr (mem_image_of_mem _ (mem_filter.mpr
      ⟨(mem_tor hm).mpr (hk x hx), hx⟩))
  obtain ⟨x, hx⟩ := hne
  refine ⟨s, hs, ⟨x, hall x hx⟩, hall, ?_⟩
  have hdisj : (s : Set ℕ).PairwiseDisjoint
      (fun n => (reduced n).filter fun z => J z ≠ 0) := by
    intro a ha b hb hab
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact hab (((mem_reduced (hs _ ha)).mp (mem_filter.mp hz).1).symm.trans
      ((mem_reduced (hs _ hb)).mp (mem_filter.mp hz').1))
  unfold centers
  rw [filter_biUnion, card_biUnion hdisj, Finset.mul_sum]
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro n hn
  obtain ⟨y, hy, he⟩ := mem_image.mp hn
  exact denominator_bound hD hf (hs n hn) he (mem_filter.mp hy).2

end KLS
