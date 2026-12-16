import ProximityPrize.SubmissionLower.TaperRank

/- Remove two disjoint simplices from a box of quotient exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Duo
open Finset TaperDebit

def oneMap (u : ℕ) (i : Quad) : Quad :=
  let a := i.1
  let s := i.2.1
  let f := i.2.2.1
  let b := i.2.2.2
  ⟨f,u+1+s-f,b,a⟩

def twoMap (z v : ℕ) (i : Quad) : Quad :=
  let a := i.1
  let s := i.2.1
  let h := i.2.2.1
  let b := i.2.2.2
  ⟨z-h,v+1+s-2*(z-h),b,a⟩

def oneSet (x y z u : ℕ) : Finset Quad :=
  if 2*(u+1) ≤ y ∧ y-2*(u+1) ≤ min (u+1) z
  then (stripe (x-u-(y-2*(u+1))) (y-2*(u+1))).image (oneMap u)
  else ∅

def twoSet (x y z v : ℕ) : Finset Quad :=
  if 2*(v+1) ≤ y+z ∧ y+z-2*(v+1) ≤ z ∧ 2*z ≤ v+1
  then (stripe (x+z-v-(y+z-2*(v+1))) (y+z-2*(v+1))).image (twoMap z v)
  else ∅

def one (x y z u : ℕ) : ℕ :=
  if 2*(u+1) ≤ y ∧ y-2*(u+1) ≤ min (u+1) z
  then (x-u-(y-2*(u+1))) * columns (y-2*(u+1))
  else 0

def two (x y z v : ℕ) : ℕ :=
  if 2*(v+1) ≤ y+z ∧ y+z-2*(v+1) ≤ z ∧ 2*z ≤ v+1
  then (x+z-v-(y+z-2*(v+1))) * columns (y+z-2*(v+1))
  else 0

theorem one_card (x y z u : ℕ) : (oneSet x y z u).card = one x y z u := by
  unfold oneSet one
  split
  · rename_i h
    rw [card_image_of_injOn,stripe_card]
    rintro ⟨a,s,f,b⟩ p ⟨a',s',f',b'⟩ p' e
    simp only [Finset.mem_coe,stripe,mem_sigma,mem_range] at p p'
    simp only [oneMap,Sigma.mk.injEq,heq_eq_eq] at e ⊢
    omega
  · exact card_empty

theorem two_card (x y z v : ℕ) : (twoSet x y z v).card = two x y z v := by
  unfold twoSet two
  split
  · rename_i h
    rw [card_image_of_injOn,stripe_card]
    rintro ⟨a,s,t,b⟩ p ⟨a',s',t',b'⟩ p' e
    simp only [Finset.mem_coe,stripe,mem_sigma,mem_range] at p p'
    simp only [twoMap,Sigma.mk.injEq,heq_eq_eq] at e ⊢
    omega
  · exact card_empty

theorem one_mem {x y z u f c b a : ℕ} (p : (⟨f,c,b,a⟩:Quad) ∈ oneSet x y z u) :
    a+b+c+f ≤ x ∧ b+2*c+3*f ≤ y ∧ f ≤ z ∧ u < c+f := by
  unfold oneSet at p
  split at p
  · rename_i h
    obtain ⟨⟨a',s,f',b'⟩,h',eq⟩ := mem_image.mp p
    simp only [stripe,mem_sigma,mem_range] at h'
    simp only [oneMap,Sigma.mk.injEq,heq_eq_eq] at eq
    omega
  · simp at p

theorem two_mem {x y z v f c b a : ℕ} (p : (⟨f,c,b,a⟩:Quad) ∈ twoSet x y z v) :
    a+b+c+f ≤ x ∧ b+2*c+3*f ≤ y ∧ f ≤ z ∧ v < c+2*f := by
  unfold twoSet at p
  split at p
  · rename_i h
    obtain ⟨⟨a',s,h₀,b'⟩,h',eq⟩ := mem_image.mp p
    simp only [stripe,mem_sigma,mem_range] at h'
    simp only [twoMap,Sigma.mk.injEq,heq_eq_eq] at eq
    omega
  · simp at p

def clipped (x y z u v : ℕ) :=
  rectangle x y z \ (oneSet x y z u ∪ twoSet x y z v)

theorem clipped_card {x y z u v : ℕ} (h : y ≤ u+v+1) :
    (clipped x y z u v).card = (rectangle x y z).card - one x y z u - two x y z v := by
  have sub : oneSet x y z u ∪ twoSet x y z v ⊆ rectangle x y z := by
    rintro ⟨f,c,b,a⟩ hp
    rw [rect_mem]
    rcases mem_union.mp hp with hp|hp
    · have := one_mem hp
      omega
    · have := two_mem hp
      omega
  have dis : Disjoint (oneSet x y z u) (twoSet x y z v) := by
    apply disjoint_left.mpr
    rintro ⟨f,c,b,a⟩ p q
    have := one_mem p
    have := two_mem q
    omega
  unfold clipped
  rw [card_sdiff_of_subset sub, card_union_of_disjoint dis,one_card,two_card,Nat.sub_sub]

theorem clipped_mem {x y z u v f c b a : ℕ}
    (p : a+b+c+f ≤ x ∧ b+2*c+3*f ≤ y ∧ f ≤ z ∧ c+f ≤ u ∧ c+2*f ≤ v) :
    (⟨f,c,b,a⟩:Quad) ∈ clipped x y z u v := by
  refine mem_sdiff.mpr ⟨(rect_mem _ _ _ _ _ _ _).mpr ⟨by omega,p.2.1,p.2.2.1⟩,?_⟩
  intro h
  rcases mem_union.mp h with h|h
  · exact (one_mem h).2.2.2.not_ge p.2.2.2.1
  · exact (two_mem h).2.2.2.not_ge p.2.2.2.2

end Duo
