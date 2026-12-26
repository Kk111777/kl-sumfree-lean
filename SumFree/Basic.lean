import Mathlib

/-! The sawtooth kernel, torsion grids and their averaging identity. -/
noncomputable section
open Finset MeasureTheory MeasureTheory.Measure
namespace KLS
abbrev 𝕋 := UnitAddCircle

def rep (x : 𝕋) : ℝ := (AddCircle.equivIco 1 0 x).val

lemma rep_mem (x : 𝕋) : 0 ≤ rep x ∧ rep x < 1 := by
  simpa [rep] using (AddCircle.equivIco 1 0 x).property

@[simp] lemma rep_cast (x : 𝕋) : ((rep x : ℝ) : 𝕋) = x :=
  AddCircle.coe_equivIco

lemma rep_coe (x : ℝ) : rep (x : 𝕋) = Int.fract x := by
  simp only [rep, AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

lemma rep_of_bounds {y : ℝ} (h : 0 ≤ y) (h' : y < 1) : rep (y : 𝕋) = y :=
  (rep_coe y).trans (Int.fract_eq_self.mpr ⟨h,h'⟩)

@[simp] lemma rep_zero : rep 0 = 0 := by simpa using rep_of_bounds (y:=0) le_rfl zero_lt_one

@[fun_prop] lemma rep_meas : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma mp_mul {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun x : 𝕋 => n • x) volume volume := by
  simpa only [natCast_zsmul] using
    (measurePreserving_zsmul (volume : Measure 𝕋) (n := (n : ℤ)) (by omega))

lemma mp_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → α}
    {f : α → ℝ} (hg : MeasurePreserving g μ μ) (hf : Measurable f) :
    (∫ x, f (g x) ∂μ) = ∫ x, f x ∂μ := by
  have H := integral_map (μ := μ) hg.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [hg.map_eq] at H
  exact H.symm

def pt (n i : ℕ) : 𝕋 := (((i : ℝ) / n : ℝ) : 𝕋)

lemma pt_rep {n i : ℕ} (hi : i < n) : rep (pt n i) = (i : ℝ) / n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact rep_of_bounds (by positivity) ((div_lt_one hn).mpr (by exact_mod_cast hi))

lemma pt_eq {n i j : ℕ} (hi : i < n) (hj : j < n) (h : pt n i = pt n j) : i = j := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e := congrArg rep h
  rw [pt_rep hi, pt_rep hj] at e
  exact_mod_cast (div_left_inj' hn.ne').mp e

lemma pt_ord {n i : ℕ} (hn : 0 < n) (hi : i.Coprime n) : addOrderOf (pt n i) = n := by
  simpa only [pt, mul_one] using AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1:ℝ)) hn hi

lemma pt_smul (n i j : ℕ) : j • pt n i = pt n (j*i) := by
  unfold pt
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_div_assoc]

lemma pt_kill {n : ℕ} (hn : 0 < n) (i : ℕ) : n • pt n i = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [pt_smul, pt, AddCircle.coe_eq_zero_iff]
  refine ⟨i, ?_⟩
  simp [mul_div_cancel_left₀ _ hn']

def tor (n : ℕ) : Finset 𝕋 := by
  classical
  exact (range n).image (pt n)

lemma mem_tor {n : ℕ} (hn : 0 < n) {x : 𝕋} : x ∈ tor n ↔ n • x = 0 := by
  classical
  simp only [tor, mem_image, mem_range, pt, AddCircle.nsmul_eq_zero_iff hn, mul_one]

lemma tor_card (n : ℕ) : (tor n).card = n := by
  classical
  unfold tor
  rw [card_image_of_injOn, card_range]
  exact fun _ hi _ hj he => pt_eq (mem_range.mp hi) (mem_range.mp hj) he

lemma tor_perm {n : ℕ} (hn : 0 < n) {b : ℕ} (hb : b.Coprime n) {w : 𝕋} (hw : n • w = 0)
    (f : 𝕋 → ℝ) :
    ∑ u ∈ tor n, f (b • u + w) = ∑ u ∈ tor n, f u := by
  classical
  let g : 𝕋 → 𝕋 := fun u => b • u + w
  have hsub : (tor n).image g ⊆ tor n := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [mem_tor hn] at hu ⊢
    simp only [g, smul_add, smul_comm n b, hu, smul_zero, hw, add_zero]
  have hinj : Set.InjOn g (tor n) := by
    intro u hu v hv he
    have h0 : n • (u-v) = 0 := by
      rw [smul_sub, (mem_tor hn).mp hu, (mem_tor hn).mp hv, sub_self]
    have h1 : b • (u-v) = 0 := by rw [smul_sub, sub_eq_zero]; exact add_right_cancel he
    have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h1)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
    rw [hb.gcd_eq_one, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul, sub_eq_zero] at hd
    exact hd
  have hm := eq_of_subset_of_card_le hsub (card_image_of_injOn hinj).ge
  calc
    _ = ∑ u ∈ (tor n).image g, f u := (sum_image hinj).symm
    _ = _ := by rw [hm]

def liftN (n : ℕ) (x : 𝕋) : 𝕋 := ((rep x / n : ℝ) : 𝕋)

lemma liftN_mul {n : ℕ} (hn : 0 < n) (x : 𝕋) : n • liftN n x = x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold liftN
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn', rep_cast]

lemma sum_rep {n : ℕ} (hn : 0 < n) (x : 𝕋) :
    ∑ u ∈ tor n, rep (x + u) = rep (n • x) + ∑ u ∈ tor n, rep u := by
  let z := n • x
  let y := liftN n z
  have hn' : 0 < (n : ℝ) := by positivity
  have hy : n • (x - y) = 0 := by rw [smul_sub, show n • y = z from liftN_mul hn _, sub_self]
  have he : ∀ u ∈ tor n, rep (y + u) = rep z / n + rep u := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hi' := mem_range.mp hi
    rw [pt_rep hi']
    unfold y liftN pt
    rw [← AddCircle.coe_add]
    apply rep_of_bounds
    · exact add_nonneg (div_nonneg (rep_mem _).1 hn'.le) (by positivity)
    rw [← add_div, div_lt_one hn']
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi'
    linarith [(rep_mem z).2]
  have h := tor_perm hn (Nat.coprime_one_left _) hy (fun u => rep (y + u))
  calc
    _ = ∑ u ∈ tor n, rep (y + (1 • u + (x-y))) := by
        apply sum_congr rfl; intro u _; rw [one_smul]; congr 1; abel
    _ = ∑ u ∈ tor n, rep (y+u) := h
    _ = ∑ u ∈ tor n, (rep z / n + rep u) := sum_congr rfl he
    _ = _ := by rw [sum_add_distrib, sum_const, tor_card, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne']

def arc (l r x : 𝕋) : ℝ := rep (x-r) - rep (x-l)

@[fun_prop] lemma arc_meas (l r : 𝕋) : Measurable (arc l r) := by
  unfold arc; fun_prop

lemma arc_sum {n : ℕ} (hn : 0 < n) (l r x : 𝕋) :
    ∑ u ∈ tor n, arc l r (x+u) = arc (n • l) (n • r) (n • x) := by
  simp only [arc, add_sub_right_comm x _ r, add_sub_right_comm x _ l,
    sum_sub_distrib, sum_rep hn, smul_sub]
  ring

lemma arc_sum_coprime {n b : ℕ} (hn : 0 < n) (hb : b.Coprime n) (l r x : 𝕋) :
    ∑ u ∈ tor n, arc l r (x+b • u) = arc (n • l) (n • r) (n • x) := by
  have h := tor_perm hn hb (w := 0) (smul_zero n) (fun u => arc l r (x+u))
  simpa only [add_zero, arc_sum hn] using h

end KLS
