import ProximityPrize.SubmissionLower.QuadAngleTerms
import ProximityPrize.SubmissionLower.QuadCubic
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cubic.Angle
open Finset Module
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
section
set_option maxHeartbeats 1600000
structure Coords (R : Type) where
  x : R
  y : R
  z : R
  v : R

def Coords.term (C : Coords R) (a b c j : ℕ) := C.x^a*C.y^b*C.z^c*C.v^j

/-- The second index records how many factors of the centered polynomial occur. -/
def Layer (u : Mode) (n r a b c j : ℕ) : Prop :=
  match u with
  | .sep m => a+b+c+r ≤ n ∧ (m-1)*j+a+2*b+2*c+r ≤ m*n
  | .flat => c=0 ∧ a+b+r ≤ n ∧ j+r ≤ 2*n
  | .one => a+b+2*c+r ≤ n ∧ j+a+b+2*c+r ≤ 2*n
  | .two m => a+b+2*c+r ≤ n ∧ (m-1)*j+b+2*c+r ≤ m*n
  | .three => a+b+2*c+r ≤ n ∧ j+a+3*c+r ≤ 2*n ∧ j+3*a+b+5*c+2*r ≤ 3*n

def box (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (u : Mode) (C : Coords R) (n r : ℕ) : Submodule k R :=
  Submodule.span k { x | ∃ a b c j, Layer u n r a b c j ∧ x=C.term a b c j }

def charge (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (u : Mode) (C : Coords R) (d e i : ℕ) : Submodule k R :=
  Submodule.span k { x | ∃ a b c, Layer u (d+e) 1 a b c (e+i) ∧ x=C.term a b c 0 }

variable {u : Mode} {l : Lead} {C : Coords R} {n r a b c j d e i : ℕ}

theorem place (h : Layer u n r a b c j) : C.term a b c j ∈ box k u C n r :=
  Submodule.subset_span ⟨a,b,c,j,h,rfl⟩
theorem pay (h : Layer u (d+e) 1 a b c (e+i)) : C.term a b c 0 ∈ charge k u C d e i :=
  Submodule.subset_span ⟨a,b,c,h,rfl⟩
theorem zero_layer : Layer u n 0 a b c j ↔ Fits u n a b c j := by
  cases u <;> simp [Layer,Fits]

theorem mono {n m r s : ℕ} (hn : n ≤ m) (hr : s ≤ r) :
    box k u C n r ≤ box k u C m s := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,b,c,j,h,rfl⟩
  apply place
  cases u with
  | sep p | two p =>
    have := Nat.mul_le_mul_left p hn
    simp only [Layer] at *; omega
  | _ => simp only [Layer] at *; omega

theorem init (hg : Good u l) : C.v ∈ box k u C 1 1 := by
  have h : Layer u 1 1 0 0 0 1 := by cases u <;> simp [Good,Layer] at * <;> omega
  simpa [Coords.term] using (place (k:=k) (C:=C) h)

theorem one : (1:R) ∈ box k u C 0 0 := by
  have h : Layer u 0 0 0 0 0 0 := by cases u <;> simp [Layer]
  simpa [Coords.term] using (place (k:=k) (C:=C) h)

private theorem binary (I J : Set R) (P : Submodule k R) (x y : R)
    (hx : x ∈ Submodule.span k I) (hy : y ∈ Submodule.span k J)
    (h : ∀ p ∈ I, ∀ q ∈ J, p*q ∈ P) : x*y ∈ P := by
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy => exact h _ hx _ hy
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ i j => rw [add_mul]; exact P.add_mem i j
  | add_right _ _ _ _ _ _ i j => rw [mul_add]; exact P.add_mem i j
  | smul_left _ _ _ _ _ i => rw [smul_mul_assoc]; exact P.smul_mem _ i
  | smul_right _ _ _ _ _ i => rw [mul_smul_comm]; exact P.smul_mem _ i

theorem product {m s : ℕ} {x y : R} (hx : x ∈ box k u C n r) (hy : y ∈ box k u C m s) :
    x*y ∈ box k u C (n+m) (r+s) := by
  refine binary _ _ _ _ _ hx hy ?_
  rintro _ ⟨a,b,c,j,h,rfl⟩ _ ⟨a',b',c',j',h',rfl⟩
  have he : Layer u (n+m) (r+s) (a+a') (b+b') (c+c') (j+j') := by
    cases u <;> simp only [Layer,Nat.mul_add] at * <;> omega
  convert (place (k:=k) (C:=C) he) using 1
  simp only [Coords.term,pow_add]; ring

theorem apply_charge {x y : R} (h : x ∈ charge k u C d e i)
    (hy : y ∈ box k u C (n+e+i) (e+i)) : x*y ∈ box k u C (d+e+n) 1 := by
  refine binary _ _ _ _ _ h hy ?_
  rintro _ ⟨a,b,c,h,rfl⟩ _ ⟨a',b',c',j,h',rfl⟩
  have he : Layer u (d+e+n) 1 (a+a') (b+b') (c+c') j := by
    cases u with
    | sep p | two p =>
      by_cases hp : p=0
      · subst p; simp only [Layer,zero_mul] at *; omega
      have h₁ : (p-1)*e+e=p*e := by rw [←Nat.succ_mul, (show (p-1).succ=p by omega)]
      have h₂ : (p-1)*i+i=p*i := by rw [←Nat.succ_mul, (show (p-1).succ=p by omega)]
      simp only [Layer,Nat.mul_add] at *; omega
    | _ => simp only [Layer] at *; omega
  convert (place (k:=k) (C:=C) he) using 1
  simp only [Coords.term,pow_add]; ring
end
section
set_option maxHeartbeats 1200000
def left : Lead → ℕ
  | .km | .kn => 1
  | _ => 0

def mid : Lead → ℕ
  | .mm => 2
  | .mn | .km => 1
  | _ => 0

def last : Lead → ℕ
  | .mn | .kn => 1
  | _ => 0

def weight (l : Lead) (a b c : ℕ) : ℕ :=
  match l with
  | .kn => 4*a + 3*b + 5*c
  | _ => 3*a + 5*b + 4*c

def Cheaper (u : Mode) (a b c i j h : ℕ) : Prop :=
  match u with
  | .sep _ => a+b+c≤ i+j+h ∧ a+2*b+2*c≤ i+2*j+2*h
  | .flat => c≤ h ∧ a+b≤ i+j
  | .one => a+b+2*c≤ i+j+2*h
  | .two _ => a+b+2*c≤ i+j+2*h ∧ b+2*c≤ j+2*h
  | .three => a+b+2*c≤ i+j+2*h ∧ a+3*c≤ i+3*h ∧ 3*a+b+5*c≤3*i+j+5*h

def Smaller (u : Mode) (l : Lead) (a b c : ℕ) : Prop :=
  Cheaper u a b c (left l) (mid l) (last l) ∧
  weight l a b c < weight l (left l) (mid l) (last l)

def Relation (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (u : Mode) (l : Lead) (C : Coords R) : Prop :=
  l=.none ∨ C.term (left l) (mid l) (last l) 0 ∈ Submodule.span k
    {p|∃ a b c, Smaller u l a b c ∧ p=C.term a b c 0}

variable {u : Mode} {l : Lead} {C : Coords R} {a b c j i n : ℕ}

private theorem split_term (C : Coords R) (a b c j i r s : ℕ) :
    C.term a b c j * C.term i r s 0 = C.term (a+i) (b+r) (c+s) j := by
  simp only [Coords.term,pow_zero,pow_add]; ring

private theorem reduce_step {a' b' c' : ℕ} (h : Smaller u l a' b' c')
    (hf : Fits u n (a+left l) (b+mid l) (c+last l) j) :
    Fits u n (a+a') (b+b') (c+c') j ∧
      weight l (a+a') (b+b') (c+c') < weight l (a+left l) (b+mid l) (c+last l) := by
  obtain ⟨he,hw⟩ := h
  constructor
  · cases u <;> simp only [Cheaper,Fits] at * <;> omega
  · cases l <;> simp only [weight] at * <;> omega

def generated (C : Coords R) (u : Mode) (l : Lead) (n : ℕ) :
    ↥(terms u l n) → R := fun p => C.term p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2

theorem reduced_term (hg : Good u l) (hr : Relation k u l C)
    (hf : Fits u n a b c j) :
    C.term a b c j ∈ Submodule.span k (Set.range (generated C u l n)) := by
  generalize he : weight l a b c = w
  induction w using Nat.strong_induction_on generalizing a b c with
  | ind w ih =>
    by_cases h : Normal l a b c
    · exact Submodule.subset_span ⟨⟨(a,b,c,j),(mem_terms hg).2 ⟨hf,h⟩⟩,rfl⟩
    have hs : l≠.none ∧ left l≤a ∧ mid l≤b ∧ last l≤c := by
      cases l <;> simp only [Normal,left,mid,last] at * <;> first | contradiction | exact ⟨by decide, by omega⟩
    obtain ⟨a,rfl⟩ : ∃ i, a=i+left l := ⟨a-left l, by omega⟩
    obtain ⟨b,rfl⟩ : ∃ i, b=i+mid l := ⟨b-mid l, by omega⟩
    obtain ⟨c,rfl⟩ : ∃ i, c=i+last l := ⟨c-last l, by omega⟩
    rw [←split_term]
    let W := Submodule.span k (Set.range (generated C u l n))
    suffices ht : ∀ q ∈ Submodule.span k {p|∃ a b c, Smaller u l a b c ∧ p=C.term a b c 0},
        C.term a b c j * q ∈ W from ht _ (hr.resolve_left hs.1)
    intro q hq
    induction hq using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hm hn => rw [mul_add]; exact W.add_mem hm hn
    | smul _ _ _ hm => rw [mul_smul_comm]; exact W.smul_mem _ hm
    | mem _ hq =>
      rcases hq with ⟨a',b',c',h',rfl⟩
      obtain ⟨hf',hw⟩ := reduce_step h' hf
      rw [split_term]
      exact ih _ (hw.trans_eq he) hf' rfl

theorem reduced (hg : Good u l) (hr : Relation k u l C) (n : ℕ) :
    box k u C n 0 ≤ Submodule.span k (Set.range (generated C u l n)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,b,c,j,h,rfl⟩
  exact reduced_term hg hr (zero_layer.mp h)

end
end Aster71.Plane.Cubic.Angle
end
set_option maxHeartbeats 1300000
noncomputable section
namespace Aster71.Plane.Cubic.Angle.Pivot
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {m : ℕ}
def whole (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R] (C : Coords R) :
    Submodule k R := Submodule.span k {(1:R),C.x,C.y,C.z}

private def low (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (m : ℕ) (l : Lead) (C : Coords R) : Submodule k R :=
  Submodule.span k {p | ∃ a b c, Smaller (.sep m) l a b c ∧ p=C.term a b c 0}

private theorem below (C : Coords R) (l : Lead) (m a b c : ℕ)
    (h : Smaller (.sep m) l a b c) :
    C.x ^ a * C.y ^ b * C.z ^ c ∈ low k m l C :=
  Submodule.subset_span ⟨a,b,c,h,by simp [Coords.term]⟩

private theorem mm (x y z v : R)
    (h : ∀ P : Submodule k R, x∈P → y∈P → z∈P → x^2∈P → x*y∈P → x*z∈P →
      y*z∈P → z^2∈P → y^2∈P) :
    Relation k (.sep m) .mm ⟨x,y,z,v⟩ := by
  apply Or.inr
  let C : Coords R := ⟨x,y,z,v⟩
  have t := below (k:=k) C .mm m
  have hv : y^2 ∈ low k m .mm C := by
    apply h
    · simpa [C] using t 1 0 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 1 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 0 1 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 2 0 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 1 1 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 1 0 1 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 1 1 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 0 2 (by simp [Smaller,Cheaper,left,mid,last,weight])
  change C.term (left .mm) (mid .mm) (last .mm) 0 ∈ low k m .mm C
  simpa [Coords.term,C,left,mid,last] using hv

private theorem mn (x y z v : R)
    (h : ∀ P : Submodule k R, x∈P → y∈P → z∈P → x^2∈P → x*y∈P → x*z∈P →
      z^2∈P → y*z∈P) :
    Relation k (.sep m) .mn ⟨x,y,z,v⟩ := by
  apply Or.inr
  let C : Coords R := ⟨x,y,z,v⟩
  have t := below (k:=k) C .mn m
  have hv : y*z ∈ low k m .mn C := by
    apply h
    · simpa [C] using t 1 0 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 1 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 0 1 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 2 0 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 1 1 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 1 0 1 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 0 2 (by simp [Smaller,Cheaper,left,mid,last,weight])
  change C.term (left .mn) (mid .mn) (last .mn) 0 ∈ low k m .mn C
  simpa [Coords.term,C,left,mid,last] using hv

private theorem km (x y z v : R)
    (h : ∀ P : Submodule k R, x∈P → y∈P → z∈P → x^2∈P → x*z∈P → x*y∈P) :
    Relation k (.sep m) .km ⟨x,y,z,v⟩ := by
  apply Or.inr
  let C : Coords R := ⟨x,y,z,v⟩
  have t := below (k:=k) C .km m
  have hv : x*y ∈ low k m .km C := by
    apply h
    · simpa [C] using t 1 0 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 1 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 0 0 1 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 2 0 0 (by simp [Smaller,Cheaper,left,mid,last,weight])
    · simpa [C] using t 1 0 1 (by simp [Smaller,Cheaper,left,mid,last,weight])
  change C.term (left .km) (mid .km) (last .km) 0 ∈ low k m .km C
  simpa [Coords.term,C,left,mid,last] using hv

private theorem solve (P : Submodule k R) {a : k} {u t : R}
    (ha : a ≠ 0) (he : a • u + t = 0) (ht : t ∈ P) : u ∈ P := by
  apply (P.smul_mem_iff ha).mp
  rw [eq_neg_of_add_eq_zero_left he]
  exact P.neg_mem ht

/-- A normalized quadratic with a nonzero yz or xy coefficient gives one
of the three admissible leading monomials. Interchange y and z if needed. -/
theorem lead (hm : 2 ≤ m) (v x y z t : R) (a b d e : k)
    (he : a • (y^2) + (b • (y*z) + (d • (z^2) + (e • (x*y) + t))) = 0)
    (hn : b≠0 ∨ e≠0)
    (ht : ∀ P : Submodule k R, x∈P → y∈P → z∈P → x^2∈P → x*z∈P → t∈P) :
    ∃ (C : Coords R) (l : Lead), C.v=v ∧ Good (.sep m) l ∧ Relation k (.sep m) l C ∧
      C.x=x ∧ y ∈ whole k C ∧ z ∈ whole k C := by
  by_cases ha : a=0
  · rw [ha,zero_smul,zero_add] at he
    by_cases hb : b=0
    · rw [hb,zero_smul,zero_add] at he
      by_cases hd : d=0
      · rw [hd,zero_smul,zero_add] at he
        refine ⟨⟨x,y,z,v⟩,.km,rfl,⟨hm,by simp⟩,km _ _ _ _ ?_,rfl,
          Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
        intro P hx hy hz hx₂ hxz
        exact solve P (hn.resolve_left (not_not.mpr hb)) he (ht P hx hy hz hx₂ hxz)
      refine ⟨⟨x,z,y,v⟩,.mm,rfl,⟨hm,by simp⟩,mm _ _ _ _ ?_,rfl,
        Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
      intro P hx hz hy hx₂ hxz hxy _ _
      exact solve P hd he (P.add_mem (P.smul_mem _ hxy) (ht P hx hy hz hx₂ hxz))
    refine ⟨⟨x,y,z,v⟩,.mn,rfl,⟨hm,by simp⟩,mn _ _ _ _ ?_,rfl,
      Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
    intro P hx hy hz hx₂ hxy hxz hz₂
    exact solve P hb he (P.add_mem (P.smul_mem _ hz₂)
      (P.add_mem (P.smul_mem _ hxy) (ht P hx hy hz hx₂ hxz)))
  refine ⟨⟨x,y,z,v⟩,.mm,rfl,⟨hm,by simp⟩,mm _ _ _ _ ?_,rfl,
    Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
  intro P hx hy hz hx₂ hxy hxz hyz hz₂
  exact solve P ha he (P.add_mem (P.smul_mem _ hyz) (P.add_mem (P.smul_mem _ hz₂)
    (P.add_mem (P.smul_mem _ hxy) (ht P hx hy hz hx₂ hxz))))

end Aster71.Plane.Cubic.Angle.Pivot
end
