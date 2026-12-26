import SumFree.Interfaces

/-! Converting the circular discrepancy to a free subset.
Indices of the inverse intervals under multiplication by m are recorded
as residues of the integer parts of a fixed real lift. -/
noncomputable section
open Finset
namespace KLS

private lemma rep_diff (u v : 𝕋) :
    rep (u-v) = rep u - rep v + (if rep u < rep v then 1 else 0) := by
  have e : u-v = ((rep u - rep v : ℝ) : 𝕋) := by
    rw [AddCircle.coe_sub, rep_cast, rep_cast]
  obtain ⟨hu,hu'⟩ := rep_mem u
  obtain ⟨hv,hv'⟩ := rep_mem v
  rw [e]
  split
  · rw [← AddCircle.coe_add_period (1:ℝ)]
    exact rep_of_bounds (by linarith) (by linarith)
  · rw [add_zero]
    exact rep_of_bounds (by linarith) (by linarith)

private lemma endpoints {k l : ℕ} (hl : 0 < l) (hk : l < k) :
    0 < rep (left k l) ∧ rep (left k l) < rep (right k l) ∧
    rep (right k l) - rep (left k l) = 1 / (↑(k+l : ℕ) : ℝ) ∧
    (k:ℝ) * rep (left k l) = (l:ℝ) * rep (right k l) ∧
    (k:ℝ) * rep (right k l) = 1 + (l:ℝ) * rep (left k l) := by
  have h : k < (k+l)*(k-l) :=
    lt_of_lt_of_le (by omega : k < k+l) (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hk))
  have hr : (l:ℝ) < k := by exact_mod_cast hk
  have hd : (0:ℝ) < (k:ℝ) - l := sub_pos.mpr hr
  rw [left,right,pt_rep h,pt_rep (hk.trans h)]
  push_cast [Nat.cast_sub hk.le]
  refine ⟨by positivity, (div_lt_div_iff_of_pos_right (by positivity)).mpr hr, ?_, ?_, ?_⟩
  all_goals field_simp <;> ring

private lemma arc_hit {k l : ℕ} (hl : 0 < l) (hk : l < k) (z : 𝕋) :
    (1 / (↑(k+l : ℕ) : ℝ)) + arc (left k l) (right k l) z =
      if rep (left k l) ≤ rep z ∧ rep z < rep (right k l) then 1 else 0 := by
  obtain ⟨_,hlt,hw,_,_⟩ := endpoints hl hk
  rw [arc,rep_diff,rep_diff,← hw]
  split_ifs <;> grind

lemma arc_zero {k l : ℕ} (hl : 0 < l) (hk : l < k) :
    arc (left k l) (right k l) 0 = -(1 / (↑(k+l:ℕ) : ℝ)) := by
  have h := arc_hit hl hk 0
  rw [rep_zero, ite_eq_right (fun he => (endpoints hl hk).1.not_ge he.1)] at h
  linarith

def hits (k l : ℕ) (A : Finset ℕ) (x : 𝕋) :=
  A.filter fun a => rep (left k l) ≤ rep (a • x) ∧ rep (a • x) < rep (right k l)

lemma signal_card {k l : ℕ} (hl : 0 < l) (hk : l < k) (A : Finset ℕ) (x : 𝕋) :
    (A.card : ℝ) / (↑(k+l : ℕ) : ℝ) + signal (left k l) (right k l) A x = (hits k l A x).card := by
  have hs := sum_congr (s₁ := A) (s₂ := A) rfl (fun a _ => arc_hit hl hk (a • x))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, sum_boole] at hs
  exact hs

/-- Attainment uses the integer-valued hit count, not continuity at endpoints. -/
lemma signal_max {k l : ℕ} (hl : 0 < l) (hk : l < k) (A : Finset ℕ) :
    ∃ x : 𝕋, ∀ y : 𝕋, signal (left k l) (right k l) A y ≤ signal (left k l) (right k l) A x := by
  classical
  let counts := (range (A.card + 1)).filter (fun n => ∃ y : 𝕋, (hits k l A y).card = n)
  have hmem (x : 𝕋) : (hits k l A x).card ∈ counts := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), x, rfl⟩
    exact card_le_card (filter_subset _ _)
  obtain ⟨n,hn,hn'⟩ := exists_max_image counts id ⟨_, hmem 0⟩
  obtain ⟨x,rfl⟩ := (mem_filter.mp hn).2
  refine ⟨x, fun y => ?_⟩
  have hle : ((hits k l A y).card : ℝ) ≤ (hits k l A x).card := by
    exact_mod_cast (show (hits k l A y).card ≤ (hits k l A x).card from hn' _ (hmem y))
  rw [← signal_card hl hk A y, ← signal_card hl hk A x] at hle
  exact le_of_add_le_add_left hle

private def tag (m : ℕ) (x : 𝕋) (a : ℕ) := ⌊(a:ℝ)*rep x⌋₊ % m

private lemma split_lift {a m i : ℕ} {x : 𝕋} (hi : tag m x a = i) :
    ∃ t : ℕ, (a:ℝ) * rep x = m * (t:ℝ) + i + rep (a • x) := by
  let n := ⌊(a:ℝ)*rep x⌋₊
  refine ⟨n / m, ?_⟩
  have h : i + m * (n / m) = n := by
    rw [← hi]; exact Nat.mod_add_div n m
  have h' : (i:ℝ) + (m:ℝ) * ((n / m : ℕ) : ℝ) = (n:ℝ) := by exact_mod_cast h
  have h0 : 0 ≤ (a:ℝ) * rep x := mul_nonneg (by positivity) (rep_mem x).1
  have hm : a • x = (((a:ℝ)*rep x : ℝ) : 𝕋) := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, rep_cast]
  rw [hm, rep_coe, Int.fract, ← natCast_floor_eq_intCast_floor h0]
  change (a:ℝ) * rep x = _ + ((a:ℝ) * rep x - (n:ℝ))
  linarith

/-- Interval bounds for a list, without imposing distinctness. -/
private lemma list_bounds {m i : ℕ} {L R : ℝ} {x : 𝕋} (Z : List ℕ)
    (hz : ∀ a ∈ Z, (L ≤ rep (a • x) ∧ rep (a • x) < R) ∧ tag m x a = i) :
    ∃ n : ℕ, (m:ℝ) * n + Z.length * ((i:ℝ) + L) ≤ Z.sum * rep x ∧
      (Z.sum : ℝ) * rep x ≤ m * (n:ℝ) + Z.length * ((i:ℝ) + R) ∧
      (0 < Z.length → (Z.sum : ℝ) * rep x < m * (n:ℝ) + Z.length * ((i:ℝ) + R)) := by
  induction Z with
  | nil => exact ⟨0, by simp⟩
  | cons a Z ih =>
    obtain ⟨n,hn,hn',_⟩ := ih (fun b hb => hz _ (List.mem_cons_of_mem _ hb))
    obtain ⟨⟨ha,ha'⟩,hi⟩ := hz a (by simp)
    obtain ⟨t,ht⟩ := split_lift hi
    refine ⟨t+n, ?_⟩
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have he : (a + (Z.sum:ℝ)) * rep x < m * ((t:ℝ)+n) + (Z.length+1:ℝ) * ((i:ℝ)+R) := by
      linarith only [ht,hn',ha']
    exact ⟨by linarith only [ht,hn,ha], he.le, fun _ => he⟩

private lemma free_fiber {k l m i : ℕ} (hl : 0 < l) (hk : l < k) (hm : 0 < m)
    {B : Finset ℕ} {x : 𝕋}
    (hB : ∀ a ∈ B, (rep (left k l) ≤ rep (a • x) ∧ rep (a • x) < rep (right k l)) ∧
      tag m x a = i) :
    Free (m*k) (m*l) B := by
  intro X Y hx hy hX hY he
  obtain ⟨a,ha,_,ha'⟩ := list_bounds X (fun z hz => hB _ (hX z hz))
  obtain ⟨b,hb,_,hb'⟩ := list_bounds Y (fun z hz => hB _ (hY z hz))
  specialize ha' (by rw [hx]; exact Nat.mul_pos hm (hl.trans hk))
  specialize hb' (by rw [hy]; exact Nat.mul_pos hm hl)
  rw [hx,he,Nat.cast_mul] at ha ha'
  rw [hy,Nat.cast_mul] at hb hb'
  obtain ⟨_,_,_,hj,hs⟩ := endpoints hl hk
  have hm' : (0:ℝ) ≤ m := by positivity
  by_cases h : b + l*i ≤ a + k*i
  · have hu := mul_le_mul_of_nonneg_left (show ((b+l*i:ℕ):ℝ) ≤ (↑(a+k*i:ℕ):ℝ) by
      exact_mod_cast h) hm'
    push_cast at hu
    linarith only [hu,ha,hb',congrArg (fun z : ℝ => (m:ℝ)*z) hj]
  · have hu := mul_le_mul_of_nonneg_left (show ((a+k*i+1:ℕ):ℝ) ≤ (↑(b+l*i:ℕ):ℝ) by
      exact_mod_cast (show a + k*i + 1 ≤ b + l*i by omega)) hm'
    push_cast at hu
    linarith only [hu,ha',hb,congrArg (fun z : ℝ => (m:ℝ)*z) hs]

/-- Pick one residue of the integer parts. Its repeated sums cannot coincide
because the two ranges meet at one excluded endpoint and span exactly one period. -/
theorem extract {k l m : ℕ} (hl : 0 < l) (hk : l < k) (hm : 0 < m) (A : Finset ℕ) (x : 𝕋) :
    ∃ B ⊆ A, Free (m*k) (m*l) B ∧
      (A.card : ℝ) / (↑(k+l : ℕ) : ℝ) + signal (left k l) (right k l) A x ≤ (m:ℝ) * B.card := by
  let S := hits k l A x
  obtain ⟨i,_,hi⟩ := exists_max_image (range m)
    (fun i => (S.filter fun a => tag m x a = i).card) ⟨0,mem_range.mpr hm⟩
  have hsize := card_le_mul_card_image_of_maps_to
    (show ∀ a ∈ S, tag m x a ∈ range m from fun a _ => mem_range.mpr (Nat.mod_lt _ hm)) _ hi
  rw [card_range,Nat.mul_comm] at hsize
  refine ⟨S.filter (fun a => tag m x a = i), ?_, ?_, ?_⟩
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · apply free_fiber hl hk hm (x := x) (i := i)
    intro a ha
    obtain ⟨hs,ht⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp hs).2,ht⟩
  · rw [signal_card hl hk A x]
    exact_mod_cast hsize

/-- With no dilation, the entire half-open hit set is free, including repeated sums. -/
theorem hits_free {k l : ℕ} (hl : 0 < l) (hk : l < k) (A : Finset ℕ) (x : 𝕋) :
    Free k l (hits k l A x) := by
  have h : Free (1*k) (1*l) (hits k l A x) := by
    apply free_fiber hl hk one_pos (x := x) (i := 0)
    intro a ha
    exact ⟨(mem_filter.mp ha).2, Nat.mod_one _⟩
  simpa only [one_mul] using h

/-- The sawtooth difference uses the same half-open convention at both endpoints. -/
lemma arc_ico {L R : 𝕋} (hlt : rep L < rep R) (z : 𝕋) :
    arc L R z = (if rep L ≤ rep z ∧ rep z < rep R then 1 else 0) - (rep R - rep L) := by
  rw [arc, rep_diff, rep_diff]
  split_ifs <;> grind

end KLS
