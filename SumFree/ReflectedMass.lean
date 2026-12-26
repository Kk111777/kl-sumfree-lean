import SumFree.Reflection
import SumFree.Visibility
import SumFree.Spacing

/-! The uniform 1/2-level set estimate for a nonempty reflected sum.
The reduction map on units counts a whole fibre at each genuine denominator. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace KLS.Reflection

variable {D n : ℕ} {f J : 𝕋 → ℝ}

/-- Numerators may be compared modulo gcd(n,D), by lifting the congruence. -/
lemma same_jump (hf : Steps D 1 f J) {x : 𝕋} (hx : addOrderOf x = n)
    {a b : ℕ} (ha : a.Coprime n) (hb : b.Coprime n) (he : a ≡ b [MOD n.gcd D]) :
    J (a • x) = J (b • x) := by
  obtain ⟨c, hca, hcb⟩ := Nat.chineseRemainder' he
  have hc : c.Coprime n := hca.gcd_eq.trans ha
  have e : c • x = a • x := nsmul_eq_nsmul_iff_modEq.mpr (by rwa [hx])
  rw [← e]
  exact hf.compatible x c b (by rw [hx]; exact hc.symm) (by rw [hx]; exact hb.symm) hcb

/-- Multiplication by the kernel of the reduction map gives distinct jumps.
Its order times φ(gcd(n,D)) is exactly φ(n). -/
theorem fibre_bound (hf : Steps D 1 f J) (hn : 0 < n) {x : 𝕋}
    (hx : addOrderOf x = n) (hj : J x ≠ 0) :
    n.totient ≤ (n.gcd D).totient * ((reduced n).filter fun z => J z ≠ 0).card := by
  let q := n.gcd D
  have hq : 0 < q := Nat.gcd_pos_of_pos_left _ hn
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hd : q ∣ n := Nat.gcd_dvd_left _ _
  let π := ZMod.unitsMap hd
  have hcard : n.totient = q.totient * Nat.card π.ker := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π
      (ZMod.unitsMap_surjective hd)).toEquiv] at h
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using h
  let S := (reduced n).filter fun z => J z ≠ 0
  let a : π.ker → ℕ := fun u => (u.val : ZMod n).val
  have hu (u : π.ker) : (a u).Coprime n := ZMod.val_coe_unit_coprime u.val
  have he (u : π.ker) : a u ≡ 1 [MOD q] := by
    have e : π u.val = 1 := u.property
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    unfold a
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val hd]
    exact congrArg Units.val e
  let ψ : π.ker → S := fun u => ⟨a u • x, by
    have hc : (addOrderOf x).Coprime (a u) := by rw [hx]; exact (hu u).symm
    refine mem_filter.mpr ⟨(mem_reduced hn).mpr (hc.addOrderOf_nsmul.trans hx), ?_⟩
    rw [same_jump hf hx (hu u) (Nat.coprime_one_left n) (he u), one_smul]
    exact hj⟩
  have hi : Function.Injective ψ := by
    intro u v e
    have hab : a u ≡ a v [MOD addOrderOf x] := nsmul_eq_nsmul_iff_modEq.mp
      (congrArg Subtype.val e : a u • x = a v • x)
    rw [hx, ← ZMod.natCast_eq_natCast_iff] at hab
    apply Subtype.ext
    apply Units.ext
    simpa only [a, ZMod.natCast_zmod_val] using hab
  rw [hcard]
  apply Nat.mul_le_mul_left
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective ψ hi

private theorem cover (hD : 0 < D) (hf : Steps D 1 f J) (hne : ∃ x, J x ≠ 0) :
    ∃ s : Finset ℕ, (∀ n ∈ s, 0 < n) ∧ (centers s).Nonempty ∧
      (∀ x, J x ≠ 0 → x ∈ centers s) ∧
      (centers s).card ≤ D.totient * ((centers s).filter fun x => J x ≠ 0).card := by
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
  have ht : (reduced n).card ≤ n.totient := by
    unfold reduced
    refine card_image_le.trans_eq ?_
    rw [Nat.totient_eq_card_coprime]
    simp only [Nat.coprime_comm (n:=n)]
  exact ht.trans ((fibre_bound hf (hs n hn) he (mem_filter.mp hy).2).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.totient_pos.mpr hD)
      (Nat.totient_dvd_of_dvd (Nat.gcd_dvd_right n D)))))


/-- Use Han–Zhong Lemma 3.3 at the scale in the reflection argument. -/
private lemma spacing (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) →
      (centers s).Nonempty →
      ((closePairs (centers s) (δ / (centers s).card)).card:ℝ) ≤
        (centers s).card / (2*(D.totient:ℝ)) := by
  obtain ⟨C,hC,h⟩ := han_zhong_spacing
  have ht : 0 < (D.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)
  let δ := min (1/5:ℝ) (1/(4*C^2*(D.totient:ℝ)^2))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have he : C * Real.sqrt δ ≤ 1/(2*(D.totient:ℝ)) := by
    rw [← le_div_iff₀' hC, Real.sqrt_le_left (by positivity)]
    refine (min_le_right _ _).trans_eq ?_
    ring
  refine ⟨δ, hd, hd', ?_⟩
  intro s hs hne
  refine le_trans ?_ ((h δ hd hd' s hs hne).trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨hm,hpos,hnear⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hm,hpos,hnear.le⟩
  · exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq (by ring)

/-- The positive constant is fixed before the function and its jumps. -/
theorem integer_mass (hD : 0 < D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ f J : 𝕋 → ℝ, Steps D 1 f J → (∃ x, J x ≠ 0) →
      ρ ≤ volume.real {x | 1/2 ≤ |f x|} := by
  have ht : 0 < (D.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)
  obtain ⟨δ,hδ,hδ',hpair⟩ := spacing hD
  refine ⟨δ/(4*D.totient), by positivity, ?_⟩
  intro f J hf hne
  obtain ⟨s,hpos,hn,hcover,hbound⟩ := cover hD hf hne
  let S := centers s
  let R := δ / (S.card:ℝ)
  let T := S.filter fun x => J x ≠ 0
  let P := (closePairs S R).image Prod.snd
  let good := T \ P
  have hS : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hn
  have hS' : (0:ℝ) < S.card := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ≤ 1 := (div_le_one hS').mpr (by linarith)
  have hG : ∀ x ∈ good, J x ≠ 0 :=
    fun _ hx => ((mem_filter (p:=fun z => J z ≠ 0)).mp (mem_sdiff.mp hx).1).2
  have hiso : ∀ x ∈ good, ∀ y : 𝕋, 0 < dist y x → dist y x < R → J y = 0 := by
    intro x hx y hd he
    by_contra hy
    have hxs : x ∈ S := (mem_filter.mp (mem_sdiff.mp hx).1).1
    apply (mem_sdiff.mp hx).2
    refine mem_image.mpr ⟨(y,x),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hcover y hy,hxs⟩,hd,he⟩
  have hcount : (S.card:ℝ)/(2*D.totient) ≤ (good.card:ℝ) := by
    have h1 : (S.card:ℝ) ≤ (D.totient:ℝ)*T.card := by exact_mod_cast hbound
    have h2 : (S.card:ℝ)/(D.totient:ℝ) ≤ T.card :=
      (div_le_iff₀ ht).mpr (by rwa [mul_comm])
    have h3 : (P.card:ℝ) ≤ (S.card:ℝ)/(2*D.totient) :=
      (Nat.cast_le.mpr Finset.card_image_le).trans (hpair s hpos hn)
    have h4 : (T.card:ℝ) ≤ (good.card:ℝ) + P.card := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card (s:=T) (t:=P)
    have hhalf : (S.card:ℝ)/D.totient = 2 * ((S.card:ℝ)/(2*D.totient)) := by ring
    linarith
  calc
    δ / (4*(D.totient:ℝ)) = ((S.card:ℝ)/(2*D.totient)) * (R/2) := by
      unfold R; field_simp; norm_num
    _ ≤ (good.card:ℝ) * (R/2) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ _ := hf.mass_of_isolated hR hR' good hG hiso

/-- Uniformity over every nonempty finite set of positive frequencies. -/
theorem mass {L R : 𝕋} {p : ℕ} (hD : 0 < D) (hp : 0 < p) (hd : D ∣ p+1)
    (hL : D • L = 0) (hR : D • R = 0) (hl : 0 < rep L) (hr : rep L < rep R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ B : Finset ℕ, B.Nonempty → (∀ b ∈ B, 0 < b) →
      ρ ≤ volume.real {x | 1/2 ≤ |G L R p B x|} := by
  obtain ⟨ρ,hρ,hm⟩ := integer_mass hD
  refine ⟨ρ,hρ,fun B hB hb => hm _ _ (structured hD hL hR hp hb) ?_⟩
  exact ⟨_, (first_jump hl hr hp (reflect hd hL) hB hb).trans_ne one_ne_zero⟩

end KLS.Reflection
