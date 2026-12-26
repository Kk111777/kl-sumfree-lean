import SumFree.Steps
import SumFree.Layers

/-! Finite and analytic statements used to assemble the proof. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace KLS

def reduced (n : ℕ) : Finset 𝕋 :=
  ((range n).filter fun a => a.Coprime n).image (pt n)

def centers (s : Finset ℕ) : Finset 𝕋 := s.biUnion reduced

lemma mem_reduced {x : 𝕋} {n : ℕ} (h : 0 < n) :
    x ∈ reduced n ↔ addOrderOf x = n := by
  simp only [reduced, mem_image, mem_filter, mem_range, pt, AddCircle.addOrderOf_eq_pos_iff h,
    mul_one, Nat.Coprime, and_assoc]

lemma mem_centers {s : Finset ℕ} (hs : ∀ n ∈ s, 0 < n) {x : 𝕋} :
    x ∈ centers s ↔ addOrderOf x ∈ s := by
  simp only [centers, mem_biUnion]
  exact ⟨fun ⟨n,hn,he⟩ => (mem_reduced (hs n hn)).mp he |>.symm ▸ hn,
    fun h => ⟨_,h,(mem_reduced (hs _ h)).mpr rfl⟩⟩

def closePairs (S : Finset 𝕋) (R : ℝ) : Finset (𝕋 × 𝕋) :=
  (S ×ˢ S).filter fun z => 0 < dist z.1 z.2 ∧ dist z.1 z.2 < R

def SparsePairs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → (centers s).Nonempty →
    ((closePairs (centers s) (δ / (centers s).card)).card : ℝ) ≤ ε * (centers s).card

def Visible : Prop :=
  ∀ D H : ℕ, 0 < D → 0 < H →
  ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ f J : 𝕋 → ℝ, Steps D H f J →
    (∃ x, J x ≠ 0) → ρ ≤ volume.real {x | η ≤ |f x|}

def Free (k l : ℕ) (B : Finset ℕ) : Prop :=
  ∀ X Y : List ℕ, X.length = k → Y.length = l →
  (∀ x ∈ X, x ∈ B) → (∀ y ∈ Y, y ∈ B) → X.sum ≠ Y.sum

def left (k l : ℕ) : 𝕋 := pt ((k+l)*(k-l)) l
def right (k l : ℕ) : 𝕋 := pt ((k+l)*(k-l)) k

def V (A : Finset ℕ) (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, (p ^ q.factorization p) ^ (A.image (vp p)).card

end KLS
