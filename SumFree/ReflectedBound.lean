import SumFree.PrimeLayers
import SumFree.ReflectedMass
import SumFree.Extraction

/-!
# Fixed half-open interval bound via reflection

Formalization of the auxiliary-prime argument in the paper.
The proof uses the spacing estimate and elementary arc and energy lemmas.
-/
noncomputable section
open Finset MeasureTheory
namespace KLS.Reflection

variable {p D : ℕ} {L R : 𝕋} {m T ρ : ℝ} {A : Finset ℕ}

/-- The origin and energy estimates in Section 4 use the same prime and the same T. -/
theorem bounds (hD : 0 < D) (hp : p.Prime) (hd : D ∣ p+1)
    (hL : D • L = 0) (hR : D • R = 0) (hl : 0 < rep L) (hr : rep L < rep R)
    (hw : rep R - rep L = 1/m) (hρ : 0 < ρ)
    (hv : ∀ B : Finset ℕ, B.Nonempty → (∀ b ∈ B, 0 < b) →
      ρ ≤ volume.real {x | 1/2 ≤ |G L R p B x|})
    (hne : A.Nonempty) (hA : ∀ a ∈ A, 0 < a) (ht : ∀ x, signal L R A x ≤ T) :
    let s := (A.image (vp p)).card
    T + A.card / m ≤ (p:ℝ)^s * T ∧ 0 < T ∧
      (s:ℝ) ≤ 32*(p:ℝ)^3*(p+1:ℝ)^2/ρ^3 * T^2 := by
  let s := A.image (vp p)
  let U := ((p:ℝ)+1)*T
  have h : Process p U (M L R p A U) := process hD hp hd hL hR hA (upper hA ht p)
  have h1 : T + A.card/m ≤ (p:ℝ)^s.card*T := by
    have he := origin_bound h
    rw [M_zero] at he
    simp only [G, smul_zero, origin hl hr, hw, sum_const, nsmul_eq_mul, U] at he
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (p:ℝ)+1 by positivity)
    unfold s
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have hm : 0 < m := one_div_pos.mp (hw ▸ sub_pos.mpr hr)
  have hN : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hT : 0 < T := by
    by_contra! hn
    have he := mul_le_mul_of_nonpos_right
      (one_le_pow₀ (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le) (n:=s.card)) hn
    linarith [div_pos hN hm]
  refine ⟨h1, hT, ?_⟩
  have hu : 0 < U := by unfold U; positivity
  refine (h.count hu hρ s ?_).trans_eq (by unfold U; ring)
  intro j hj
  obtain ⟨a,ha,he⟩ := mem_image.mp hj
  simp_rw [increment]
  exact hv (block A p j) ⟨a, mem_filter.mpr ⟨ha,he⟩⟩ fun b hb => hA b (mem_filter.mp hb).1

def rate (p : ℕ) (ρ m : ℝ) :=
  (Real.sqrt (32*(p:ℝ)^3*(p+1:ℝ)^2/ρ^3 * Real.log p + m^2))⁻¹

theorem finish {N s : ℕ} (hn : 0 < N) (hp : 0 < p) (hm : 0 < m)
    (hρ : 0 < ρ) (ht : 0 < T) (h1 : T + (N:ℝ)/m ≤ (p:ℝ)^s*T)
    (h2 : (s:ℝ) ≤ 32*(p:ℝ)^3*(p+1:ℝ)^2/ρ^3 * T^2) :
    rate p ρ m * Real.sqrt (Real.log N) ≤ T := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hN : 0 < (N:ℝ) := by positivity
  have hlog := Real.log_natCast_nonneg p
  have e : (N:ℝ) ≤ (p:ℝ)^s*(m*T) := by
    rw [mul_left_comm, ← div_le_iff₀' hm]
    linarith
  have h := Real.log_le_log hN e
  rw [Real.log_mul (pow_pos hp' s).ne' (mul_pos hm ht).ne', Real.log_pow] at h
  have hu : Real.log (m*T) ≤ (m*T)^2 := by
    nlinarith [Real.log_le_sub_one_of_pos (mul_pos hm ht), sq_nonneg (m*T-1)]
  unfold rate
  rw [inv_mul_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by positivity)]
  linarith only [h, hu, mul_le_mul_of_nonneg_right h2 hlog]

/-- The proof works for every fixed rational arc strictly inside the unit interval.
Here m is the reciprocal of the arc length and need not be integral. -/
theorem rational_bound (hD : 0 < D) (hL : D • L = 0) (hR : D • R = 0)
    (hl : 0 < rep L) (hr : rep L < rep R) (hw : rep R - rep L = 1/m) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, 0 < a) →
      ∀ T : ℝ, (∀ x, signal L R A x ≤ T) → c * Real.sqrt (Real.log A.card) ≤ T := by
  have hm : 0 < m := one_div_pos.mp (hw ▸ sub_pos.mpr hr)
  obtain ⟨p,hp,hd⟩ := prime_exists hD
  obtain ⟨ρ,hρ,hv⟩ := mass hD hp.pos hd hL hR hl hr
  have hlog := Real.log_natCast_nonneg p
  refine ⟨rate p ρ m, by unfold rate; positivity, ?_⟩
  intro A hne hA T ht
  obtain ⟨h1,hT,h2⟩ := bounds hD hp hd hL hR hl hr hw hρ hv hne hA ht
  exact finish (card_pos.mpr hne) hp.pos hm hρ hT h1 h2

variable {k l : ℕ}

private lemma geometry (hl : 0 < l) (hk : l < k) :
    0 < rep (left k l) ∧ rep (left k l) < rep (right k l) ∧
    rep (right k l) - rep (left k l) = 1 / ((k:ℝ)+l) := by
  have h : k < (k+l)*(k-l) :=
    lt_of_lt_of_le (by omega : k < k+l) (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hk))
  have hr : (l:ℝ) < k := by exact_mod_cast hk
  have hd : (0:ℝ) < (k:ℝ) - l := sub_pos.mpr hr
  rw [left,right,pt_rep h,pt_rep (hk.trans h)]
  push_cast [Nat.cast_sub hk.le]
  refine ⟨by positivity, (div_lt_div_iff_of_pos_right (by positivity)).mpr hr, ?_⟩
  field_simp

theorem fixed_max (k l : ℕ) (hl : 0 < l) (hk : l < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, 0 < a) →
      ∃ x : 𝕋, (∀ y : 𝕋, (hits k l A y).card ≤ (hits k l A x).card) ∧
        (A.card:ℝ) / ((k:ℝ)+l) + c * Real.sqrt (Real.log A.card) ≤ (hits k l A x).card := by
  have hd : 0 < (k+l)*(k-l) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨ha,hb,hw⟩ := geometry hl hk
  obtain ⟨c,hc,h⟩ := rational_bound hd (pt_kill hd l) (pt_kill hd k) ha hb hw
  refine ⟨c,hc,?_⟩
  intro A hne hA
  obtain ⟨x,hx⟩ := signal_max hl hk A
  refine ⟨x, ?_, ?_⟩
  · intro y
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← signal_card hl hk A y, ← signal_card hl hk A x]
    exact add_le_add_right (hx y) _
  · rw [← signal_card hl hk A x, Nat.cast_add]
    exact add_le_add_right (h A hne hA _ hx) _


/-- Convert representatives on the circle into the fractional parts of real products. -/
private lemma real_hits (hl : 0 < l) (hk : l < k) (A : Finset ℕ) (x : ℝ) :
    (A.filter fun a : ℕ =>
      (l:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2) ≤ Int.fract ((a:ℝ)*x) ∧
      Int.fract ((a:ℝ)*x) < (k:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2)) = hits k l A (x:𝕋) := by
  have h : k < (k+l)*(k-l) :=
    lt_of_lt_of_le (by omega : k < k+l) (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hk))
  have e : (((k+l)*(k-l):ℕ):ℝ) = (k:ℝ)^2 - (l:ℝ)^2 := by
    push_cast [Nat.cast_sub hk.le]
    ring
  ext a
  simp only [hits, mem_filter, left, right, pt_rep h, pt_rep (hk.trans h), e,
    ← AddCircle.coe_nsmul, nsmul_eq_mul, rep_coe]

open scoped Pointwise in
private theorem disjoint_hits (hl : 0 < l) (hk : l < k) (A : Finset ℕ) (x : 𝕋) :
    Disjoint (∑ _ : Fin k, (hits k l A x : Set ℕ))
      (∑ _ : Fin l, (hits k l A x : Set ℕ)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨f,hf,hf'⟩ := (Set.mem_fintype_sum _ _).mp hz
  obtain ⟨g,hg,hg'⟩ := (Set.mem_fintype_sum _ _).mp hz'
  apply hits_free hl hk A x (List.ofFn f) (List.ofFn g) List.length_ofFn List.length_ofFn
    (List.forall_mem_ofFn_iff.mpr hf) (List.forall_mem_ofFn_iff.mpr hg)
  rw [Fin.sum_ofFn, Fin.sum_ofFn, hf', hg']

open scoped Pointwise in
/-- A single maximizer for the specified half-open interval gives the required
subset. All quantities in the statement use only Mathlib definitions. -/
theorem fixed_interval (k l : ℕ) (hl : 0 < l) (hk : l < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℕ, A.card = N →
      (∀ a ∈ A, 0 < a) →
      let B := fun x : ℝ => A.filter fun a : ℕ =>
        (l:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2) ≤ Int.fract ((a:ℝ)*x) ∧
        Int.fract ((a:ℝ)*x) < (k:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2)
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ (∀ y : ℝ, (B y).card ≤ (B x).card) ∧
        (N:ℝ) / ((k:ℝ)+l) + c * Real.sqrt (Real.log N) ≤ (B x).card ∧
        Disjoint (∑ _ : Fin k, (B x : Set ℕ)) (∑ _ : Fin l, (B x : Set ℕ)) := by
  obtain ⟨c,hc,h⟩ := fixed_max k l hl hk
  refine ⟨c,hc,?_⟩
  intro N hN A hcard hA
  subst N
  obtain ⟨x,hx,he⟩ := h A (card_pos.mp hN) hA
  refine ⟨rep x, (rep_mem x).1, (rep_mem x).2, ?_⟩
  simp only [real_hits hl hk, rep_cast]
  exact ⟨fun y => hx (y:𝕋), he, disjoint_hits hl hk A x⟩

open scoped Pointwise in
/-- Discrete conclusion. An element can be chosen in any number of summands. -/
theorem sumset_bound (k l : ℕ) (hl : 0 < l) (hk : l < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℕ, A.card = N →
      (∀ a ∈ A, 0 < a) → ∃ B ⊆ A,
        Disjoint (∑ _ : Fin k, (B : Set ℕ)) (∑ _ : Fin l, (B : Set ℕ)) ∧
        (N:ℝ) / ((k:ℝ)+l) + c * Real.sqrt (Real.log N) ≤ B.card := by
  obtain ⟨c,hc,h⟩ := fixed_interval k l hl hk
  refine ⟨c,hc,?_⟩
  intro N hN A hcard hA
  obtain ⟨x,_,_,_,he,hf⟩ := h N hN A hcard hA
  exact ⟨_, filter_subset _ _, hf, he⟩

/-- The reflection identity in real coordinates, for every u, including grid hits
at endpoints. Primality is only needed later, when permuting p-adic digits. -/
theorem indicator_identity (k l p : ℕ) (hl : 0 < l) (hk : l < k)
    (hp : 0 < p) (hd : k^2 - l^2 ∣ p+1) (u : ℝ) :
    let α := (l:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2)
    let β := (k:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2)
    let f := fun a b z : ℝ =>
      (if a ≤ Int.fract z ∧ Int.fract z < b then (1:ℝ) else 0) - 1 / ((k:ℝ)+l)
    ∑ i ∈ range p, f α β (u + (i:ℝ)/p) = -f (1-β) (1-α) (p*u) := by
  have h : k < (k+l)*(k-l) :=
    lt_of_lt_of_le (by omega : k < k+l) (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hk))
  have e : (((k+l)*(k-l):ℕ):ℝ) = (k:ℝ)^2 - (l:ℝ)^2 := by
    push_cast [Nat.cast_sub hk.le]
    ring
  have ed : (k+l)*(k-l) = k^2 - l^2 := by
    apply Nat.cast_injective (R:=ℝ)
    rw [e, Nat.cast_sub (Nat.pow_le_pow_left hk.le 2), Nat.cast_pow, Nat.cast_pow]
  rw [← ed] at hd
  obtain ⟨ha,hb,hw⟩ := geometry hl hk
  have ha' : rep (left k l) = (l:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2) := by
    rw [left, pt_rep (hk.trans h), e]
  have hb' : rep (right k l) = (k:ℝ) / ((k:ℝ)^2 - (l:ℝ)^2) := by
    rw [right, pt_rep h, e]
  have hr : rep (-right k l) < rep (-left k l) := by
    rw [rep_neg (ha.trans hb), rep_neg ha]; linarith
  have hw' : rep (-left k l) - rep (-right k l) = 1/((k:ℝ)+l) := by
    rw [rep_neg (ha.trans hb), rep_neg ha]; linarith
  have es := reflection_sum (L:=left k l) (R:=right k l) hp hd
    (pt_kill (by omega) l) (pt_kill (by omega) k) (u:𝕋)
  rw [tor, sum_image (fun _ hi _ hj => pt_eq (mem_range.mp hi) (mem_range.mp hj))] at es
  simp only [arc_ico hb, arc_ico hr, hw, hw'] at es
  simp only [rep_neg ha, rep_neg (ha.trans hb), ha', hb',
    pt, ← AddCircle.coe_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, rep_coe] at es
  exact es

end KLS.Reflection
