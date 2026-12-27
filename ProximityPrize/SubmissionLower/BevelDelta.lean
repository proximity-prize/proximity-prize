import ProximityPrize.SubmissionLower.BevelCount
set_option linter.all false
set_option Elab.async false

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable {Y₀ Y₁ X₀ X₁ : ℕ}

def baseLine (a w Y₀ m : ℕ) := ∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i),
  (j/2+1) * ∑ r ∈ range (Y₀-i-j), ceil4 (height a w i j m-r)

def pocket (Y₀ : ℕ) : Finset Quad := (range Y₀).sigma fun i =>
  (range (Y₀-i)).sigma fun j => (range (j/2+1)).sigma fun _ => range (Y₀-i-j)
def corner (a w z m : ℕ) (v : Quad) :=
  height a w v.1 v.2.1 m - v.2.2.2 - 4*(z-v.2.2.1)
def surplus (a w z Y₀ m : ℕ) :=
  ∑ v ∈ pocket Y₀,delta34 (corner a w z m v)

theorem split_gain (a w z Y₀ m : ℕ) :
    savings a w z Y₀ m = baseLine a w Y₀ m + surplus a w z Y₀ m := by
  unfold savings baseLine surplus rowGain pocket
  simp only [sum_sigma,corner,sum_add_distrib,sum_const,card_range,smul_eq_mul]

theorem mem_pocket : ⟨i,j,d,r⟩ ∈ pocket Y₀ ↔
    i < Y₀ ∧ j < Y₀-i ∧ d < j/2+1 ∧ r < Y₀-i-j := by
  simp only [pocket,mem_sigma,mem_range]

theorem pocket_mono (h : Y₀ ≤ Y₁) : pocket Y₀ ⊆ pocket Y₁ := by
  rintro ⟨i,j,d,r⟩ hv
  rw [mem_pocket] at hv ⊢
  omega

def triangle (n : ℕ) := (range n).sigma fun i => range (n-i)
theorem triangle_card (n : ℕ) : (triangle n).card = n*(n+1)/2 := by
  have he (n : ℕ) : 2*(∑ i ∈ range n,(n-i)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : ∑ i ∈ range n,(n+1-i) = ∑ i ∈ range n,(n-i+1) :=
        sum_congr rfl fun i hi => by have := mem_range.mp hi;omega
      rw [sum_range_succ,hh,sum_add_distrib,sum_const,card_range,smul_eq_mul]
      rw [show n+1-n=1 by omega]
      linarith only [ih]
  simp only [triangle,card_sigma,card_range]
  have := he n
  omega

def activeCorner (a w z Y₀ m : ℕ) :=
  (pocket Y₀).filter fun v => 0 < corner a w z m v

def stamp (Y₀ : ℕ) (v : Quad) : (Σ _ : ℕ, ℕ) × ℕ × ℕ :=
  (⟨v.2.1-2*v.2.2.1,v.2.2.2⟩,Y₀-v.1-v.2.1,v.2.2.1)

theorem stamp_inj (Y₀ : ℕ) : Set.InjOn (stamp Y₀) (↑(pocket Y₀)) := by
  rintro ⟨i,j,d,r⟩ h₁ ⟨i',j',d',r'⟩ h₂ he
  have hs := mem_pocket.mp h₁
  have ht := mem_pocket.mp h₂
  have hd := congrArg (fun z => z.2.2) he
  have hj := congrArg (fun z => z.1.1) he
  have hi := congrArg (fun z => z.2.1) he
  have hr := congrArg (fun z => z.1.2) he
  simp only [stamp] at hd hj hi hr
  rw [show i=i' by omega,show j=j' by omega,show d=d' by omega,show r=r' by omega]

theorem active_bound (hZ : m+w+Y₀ ≤ a+4*z+X₀) :
    (activeCorner a w z Y₀ m).card ≤
      ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1)) := by
  have hh : (activeCorner a w z Y₀ m).image (stamp Y₀) ⊆
      triangle (X₀/2+1) ×ˢ (range (X₀+1) ×ˢ range (Y₀/2+1)) := by
    intro x hx
    obtain ⟨⟨i,j,d,r⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hg,he⟩ := mem_filter.mp hv
    have ht := mem_pocket.mp hg
    simp only [corner,height] at he
    simp only [stamp,mem_product,triangle,mem_sigma,mem_range]
    omega
  have h₁ := card_le_card hh
  rw [card_image_of_injOn ((stamp_inj Y₀).mono (show (↑(activeCorner a w z Y₀ m) : Set Quad)
    ⊆ ↑(pocket Y₀) from fun v hv => (mem_filter.mp hv).1)),card_product,card_product,
    card_range,card_range,triangle_card] at h₁
  exact h₁

end Aster71.Bevel
end
end
