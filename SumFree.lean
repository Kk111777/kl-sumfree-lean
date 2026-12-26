import SumFree.ReflectedBound

/-! One-sided discrepancy for an arbitrary rational interval. -/
open Finset
namespace KLS.Reflection

/-- The analytic argument also applies to any fixed rational interval strictly
inside (0,1). No restriction on its length or the orders of its endpoints. -/
theorem rational_interval (D s t : ℕ) (hs : 0 < s) (hst : s < t) (ht : t < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, 0 < a) →
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧
        (A.card:ℝ) * (((t:ℝ)-s)/D) + c * Real.sqrt (Real.log A.card) ≤
          ((A.filter fun a : ℕ =>
            Int.fract ((a:ℝ)*x) ∈ Set.Ico ((s:ℝ)/D) ((t:ℝ)/D)).card:ℝ) := by
  classical
  have hp : 0 < D := by omega
  have hd : 0 < (D:ℝ) := by positivity
  have hl : 0 < KLS.rep (KLS.pt D s) := by rw [KLS.pt_rep (hst.trans ht)]; positivity
  have hr : KLS.rep (KLS.pt D s) < KLS.rep (KLS.pt D t) := by
    rw [KLS.pt_rep (hst.trans ht), KLS.pt_rep ht, div_lt_div_iff_of_pos_right hd]
    exact_mod_cast hst
  let w := ((t:ℝ)-s)/D
  have hw : KLS.rep (KLS.pt D t) - KLS.rep (KLS.pt D s) = 1/w⁻¹ := by
    rw [KLS.pt_rep ht, KLS.pt_rep (hst.trans ht), ← sub_div, one_div, inv_inv]
  obtain ⟨c,hc,h⟩ := KLS.Reflection.rational_bound hp (KLS.pt_kill hp s) (KLS.pt_kill hp t) hl hr hw
  refine ⟨c,hc,?_⟩
  intro A hn ha
  let B := fun x : ℝ => A.filter fun a : ℕ =>
    Int.fract ((a:ℝ)*x) ∈ Set.Ico ((s:ℝ)/D) ((t:ℝ)/D)
  have card (x : KLS.𝕋) :
      ((B (KLS.rep x)).card:ℝ) = (KLS.signal (KLS.pt D s) (KLS.pt D t) A x : ℝ) + A.card*w := by
    have he (a : ℕ) : KLS.rep (a • x) = Int.fract ((a:ℝ)*KLS.rep x) := by
      rw [← KLS.rep_coe, ← nsmul_eq_mul, AddCircle.coe_nsmul, KLS.rep_cast]
    simp only [KLS.signal, KLS.arc_ico hr, he, KLS.pt_rep ht, KLS.pt_rep (hst.trans ht),
      sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, ← sub_div, w, sub_add_cancel]
    rfl
  let C := (range (A.card+1)).filter fun n => ∃ x : KLS.𝕋, (B (KLS.rep x)).card = n
  have mem (x : KLS.𝕋) : (B (KLS.rep x)).card ∈ C :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _))),x,rfl⟩
  obtain ⟨n,hc',hmax⟩ := exists_max_image C id ⟨_,mem 0⟩
  obtain ⟨x,rfl⟩ := (mem_filter.mp hc').2
  have hx : ∀ y, KLS.signal (KLS.pt D s) (KLS.pt D t) A y ≤
      KLS.signal (KLS.pt D s) (KLS.pt D t) A x := by
    intro y
    have hle : ((B (KLS.rep y)).card:ℝ) ≤ (B (KLS.rep x)).card :=
      Nat.cast_le.mpr (hmax _ (mem y))
    rw [card y, card x] at hle
    exact le_of_add_le_add_right hle
  refine ⟨KLS.rep x, (KLS.rep_mem x).1, (KLS.rep_mem x).2, ?_⟩
  change (A.card:ℝ)*w + c * Real.sqrt (Real.log A.card) ≤ ((B (KLS.rep x)).card:ℝ)
  rw [card x, add_comm]
  exact add_le_add_left (h A hn ha _ hx) _

open Filter Topology

/-- Move every hit strictly inside the interval with a single small right shift. -/
theorem perturb_to_open {α β x : ℝ} (hβ : β ≤ 1) (hx : 0 ≤ x) (hx' : x < 1)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) :
    ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧
      (A.filter fun a : ℕ => Int.fract ((a:ℝ)*x) ∈ Set.Ico α β) ⊆
      (A.filter fun a : ℕ => Int.fract ((a:ℝ)*y) ∈ Set.Ioo α β) := by
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ A,
      Int.fract ((a:ℝ)*x) ∈ Set.Ico α β → Int.fract ((a:ℝ)*(x+t)) ∈ Set.Ioo α β := by
    rw [eventually_all_finset]
    intro a ha
    have hap : 0 < (a:ℝ) := Nat.cast_pos.mpr (hA _ ha)
    let u := Int.fract ((a:ℝ)*x)
    by_cases hu : u ∈ Set.Ico α β
    · have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (β-u)/a :=
        eventually_lt_nhds (div_pos (sub_pos.mpr hu.2) hap) |>.filter_mono nhdsWithin_le_nhds
      filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
      intro _
      have ht0 : 0 < (a:ℝ)*t := mul_pos hap ht'
      have hlt : u + a*t < β := by
        linarith [(lt_div_iff₀' hap).mp ht]
      have he : Int.fract ((a:ℝ)*(x+t)) = u + a*t := by
        have h0 : 0 ≤ u + a*t := add_nonneg (Int.fract_nonneg _) ht0.le
        rw [mul_add, ← rep_coe, AddCircle.coe_add,
          ← rep_of_bounds h0 (hlt.trans_le hβ), AddCircle.coe_add]
        simp only [u, ← rep_coe, rep_cast]
      rw [he]
      exact ⟨hu.1.trans_lt (lt_add_of_pos_right _ ht0), hlt⟩
    · exact Eventually.of_forall fun _ h => (hu h).elim
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1-x :=
    eventually_lt_nhds (sub_pos.mpr hx') |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,he,ht,ht'⟩ := (hall.and (hlt.and (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))))).exists
  refine ⟨x+t, add_nonneg hx (le_of_lt ht'), by linarith, ?_⟩
  intro a ha
  obtain ⟨ha,hax⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, he _ ha hax⟩

/-- The open interval has the same lower bound as the half-open interval. -/
theorem open_interval (D s t : ℕ) (hs : 0 < s) (hst : s < t) (ht : t < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, 0 < a) →
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧
        (A.card:ℝ) * (((t:ℝ)-s)/D) + c * Real.sqrt (Real.log A.card) ≤
          ((A.filter fun a : ℕ =>
            Int.fract ((a:ℝ)*x) ∈ Set.Ioo ((s:ℝ)/D) ((t:ℝ)/D)).card:ℝ) := by
  obtain ⟨c,hc,h⟩ := rational_interval D s t hs hst ht
  refine ⟨c,hc,?_⟩
  intro A hn ha
  obtain ⟨x,hx,hx',hb⟩ := h A hn ha
  have hd : 0 < D := by omega
  have hβ : (t:ℝ)/D ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ht.le)
  obtain ⟨y,hy,hy',hsub⟩ := perturb_to_open (α := (s:ℝ)/D) hβ hx hx' A ha
  exact ⟨y,hy,hy',hb.trans (Nat.cast_le.mpr (card_le_card hsub))⟩

end KLS.Reflection

open KLS.Reflection
open scoped Pointwise
noncomputable section
namespace KLS.Extrema

/-- All hit counts attained by a dilation in [0,1). -/
def outcomes (f : ℝ → Finset ℕ) : Set ℕ :=
  {n | ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ (f x).card = n}

/-- The supremum is an attained maximum since the counts are bounded natural numbers. -/
lemma attained (A : Finset ℕ) (f : ℝ → Finset ℕ) (hf : ∀ x, f x ⊆ A) :
    IsGreatest (outcomes f) (sSup (outcomes f)) := by
  have b : BddAbove (outcomes f) := by
    refine ⟨A.card, ?_⟩
    rintro _ ⟨x,_,_,rfl⟩
    exact card_le_card (hf x)
  have e : (outcomes f).Nonempty := ⟨_,0,le_rfl,zero_lt_one,rfl⟩
  exact ⟨Nat.sSup_mem e b, fun _ h => le_csSup b h⟩

/-- Theorem 1.1 in maximum form. Both endpoint conventions give the same maximum. -/
theorem interval_max (D s t : ℕ) (hs : 0 < s) (hst : s < t) (ht : t < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty → (∀ a ∈ A, 0 < a) →
      let lo := (s:ℝ)/D
      let hi := (t:ℝ)/D
      let F := fun x : ℝ => A.filter fun a : ℕ => Int.fract ((a:ℝ)*x) ∈ Set.Ico lo hi
      let G := fun x : ℝ => A.filter fun a : ℕ => Int.fract ((a:ℝ)*x) ∈ Set.Ioo lo hi
      sSup (outcomes F) = sSup (outcomes G) ∧
      (A.card:ℝ)*(hi-lo) + c*Real.sqrt (Real.log A.card) ≤
        ((sSup (outcomes F) : ℕ) : ℝ) := by
  obtain ⟨c,hc,h⟩ := rational_interval D s t hs hst ht
  refine ⟨c,hc,?_⟩
  intro A hn ha lo hi F G
  have posD : 0 < D := by omega
  have h1 := attained A F (fun _ => filter_subset _ _)
  have h2 := attained A G (fun _ => filter_subset _ _)
  have hh : hi ≤ 1 := (div_le_one (by positivity : 0 < (D:ℝ))).mpr (by exact_mod_cast ht.le)
  constructor
  · apply le_antisymm
    · obtain ⟨x,hx,hx',he⟩ := h1.1
      obtain ⟨y,hy,hy',sub⟩ := perturb_to_open (α:=lo) hh hx hx' A ha
      rw [← he]
      exact (card_le_card sub).trans (h2.2 ⟨y,hy,hy',rfl⟩)
    · obtain ⟨x,hx,hx',he⟩ := h2.1
      rw [← he]
      refine le_trans ?_ (h1.2 (show (F x).card ∈ outcomes F from ⟨x,hx,hx',rfl⟩))
      apply card_le_card
      intro a am
      obtain ⟨a1,a2,a3⟩ := mem_filter.mp am
      exact mem_filter.mpr ⟨a1,a2.le,a3⟩
  · obtain ⟨x,hx,hx',he⟩ := h A hn ha
    change (A.card:ℝ)*((t:ℝ)/D-(s:ℝ)/D) + c*Real.sqrt (Real.log A.card) ≤
      ((sSup (outcomes F) : ℕ) : ℝ)
    rw [← sub_div]
    exact he.trans (Nat.cast_le.mpr (h1.2 ⟨x,hx,hx',rfl⟩))

/-- Possible sizes of sum-free subsets of A, with repetitions allowed in each sum. -/
def sizes (k l : ℕ) (A : Finset ℕ) : Set ℕ :=
  {n | ∃ B ⊆ A, Disjoint (∑ _ : Fin k, (B : Set ℕ)) (∑ _ : Fin l, (B : Set ℕ)) ∧ B.card = n}

/-- The inner maxima in the definition of M, over all N-element sets of positive integers. -/
def maxima (k l N : ℕ) : Set ℕ :=
  {m | ∃ A : Finset ℕ, A.card = N ∧ (∀ a ∈ A, 0 < a) ∧ IsGreatest (sizes k l A) m}

/-- Corollary 1.2 in min-max form. The outer minimum is attained. -/
theorem minmax (k l : ℕ) (hl : 0 < l) (hk : l < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    IsLeast (maxima k l N) (sInf (maxima k l N)) ∧
    (N:ℝ)/((k:ℝ)+l) + c*Real.sqrt (Real.log N) ≤ ((sInf (maxima k l N) : ℕ) : ℝ) := by
  obtain ⟨c,hc,h⟩ := sumset_bound k l hl hk
  refine ⟨c,hc,?_⟩
  intro N hn
  have ex : (maxima k l N).Nonempty := by
    let A := Finset.Ioc 0 N
    have hA : A.card = N := by simp [A]
    have pos : ∀ a ∈ A, 0 < a := fun _ ha => (Finset.mem_Ioc.mp ha).1
    obtain ⟨B,hb,hd,_⟩ := h N hn A hA pos
    have b : BddAbove (sizes k l A) := by
      refine ⟨N, ?_⟩
      rintro _ ⟨U,hu,_,rfl⟩
      exact (card_le_card hu).trans_eq hA
    exact ⟨_,A,hA,pos,Nat.sSup_mem ⟨_,B,hb,hd,rfl⟩ b,fun _ hm => le_csSup b hm⟩
  have mem := Nat.sInf_mem ex
  refine ⟨⟨mem, fun _ hy => csInf_le (OrderBot.bddBelow _) hy⟩, ?_⟩
  obtain ⟨A,hnA,ha,hm⟩ := mem
  obtain ⟨B,hb,hd,he⟩ := h N hn A hnA ha
  exact he.trans (Nat.cast_le.mpr (hm.2 ⟨B,hb,hd,rfl⟩))

end KLS.Extrema
end

#print axioms KLS.Reflection.rational_interval
#print axioms KLS.Reflection.open_interval
#print axioms KLS.Reflection.indicator_identity
#print axioms KLS.Reflection.fixed_interval
#print axioms KLS.Reflection.sumset_bound
#print axioms KLS.Reflection.reflection_sum
#print axioms KLS.Reflection.cancellation
#print axioms KLS.han_zhong_spacing
#print axioms KLS.Extrema.interval_max
#print axioms KLS.Extrema.minmax
