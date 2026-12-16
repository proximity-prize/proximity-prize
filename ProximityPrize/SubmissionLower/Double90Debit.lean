import ProximityPrize.SubmissionLower.Link09Rank24Base
import ProximityPrize.SubmissionLower.TwinCounts
section set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TwinCone.Fixed

theorem good_floor {a b c f r u v g : Int} (sg : signs a b c f r u v) (hg : g ≤ 0) :
    good a b c f r u v g := by
  unfold signs at sg
  simp only [good,TwinBudget.facets,List.forall_mem_cons,forall_empty,and_true,TwinBudget.dot]
  omega

theorem plateau {a a' b c f r u v g : Int} (ha : r+c+2*f ≤ a)
    (h : good a' b c f r u v g) : good a b c f r u v g := by
  simp only [good,TwinBudget.facets,List.forall_mem_cons,forall_empty,and_true,TwinBudget.dot] at h ⊢
  omega

end TwinCone.Fixed
end
section

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000
namespace Koala6978.Jet4.Row4Bank24000.PivotOpt24000
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder valueForm bandSpace_mul)
open Contact83AnchorPivot82180 (E mon poly Term sound_monomial poly_band poly_order)
open MvPolynomial

def key (e : E) : ℕ :=
  581382723 * e.a + 387588482 * e.b + 193794242 * e.c + 13921 * e.f
noncomputable def encode : Form →ₐ[Geom] Polynomial Geom :=
  aeval (fun i => (Polynomial.X : Polynomial Geom) ^ (![581382723, 387588482, 193794242, 13921] i : ℕ))
private theorem encode_mon (e : E) : encode (mon e) = Polynomial.X ^ key e := by
  simp [mon, encode, key, ← pow_mul, ← pow_add]
private theorem degree_le (xs : List Term) (v : ℕ)
    (h : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly xs)).degree ≤ (v : ℕ) := by
  induction xs with
  | nil => simp [poly]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    rw [poly, map_add, map_zsmul, encode_mon]
    apply Polynomial.degree_add_le_of_degree_le _ (ih hr)
    rw [← Int.cast_smul_eq_zsmul (R := Geom)]
    exact (Polynomial.degree_smul_le _ _).trans ((Polynomial.degree_X_pow_le _).trans
      (WithBot.coe_le_coe.mpr (of_decide_eq_true hp)))
private theorem leading {e : E} {v : ℕ} (xs : List Term) (h : v < key e)
    (ht : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly ((1, e) :: xs))).degree = (key e : ℕ) := by
  rw [poly, one_zsmul, map_add, encode_mon, Polynomial.degree_add_eq_left_of_degree_lt,
    Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact (degree_le xs _ ht).trans_lt (WithBot.coe_lt_coe.mpr h)

def idx (b c f : Int) : Int := b+2*c+3*f

def code (a b c f : Int) : Int :=
  581382723*a + 387588482*b + 193794242*c + 13921*f

open TwinCone.Fixed (signs)
open scoped Pointwise
noncomputable def caps (u v : Int) : Submodule Geom Form :=
  restrictSupport Geom { t | (t 2 : Int) + t 3 ≤ u ∧ (t 2 : Int) + 2 * t 3 ≤ v }

theorem caps_mul {u v w t : Int} {P Q : Form} (hp : P ∈ caps u v) (hq : Q ∈ caps w t) :
    P * Q ∈ caps (u+w) (v+t) := by
  classical
  apply (mem_restrictSupport_iff Geom).mpr
  intro m hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
  have h1 := (mem_restrictSupport_iff Geom).mp hp ha
  have h2 := (mem_restrictSupport_iff Geom).mp hq hb
  simp only [Set.mem_setOf_eq,Finsupp.add_apply] at h1 h2 ⊢
  omega

theorem mon_caps (e : E) {u v : Int} (h1 : (e.c : Int)+e.f ≤ u) (h2 : (e.c : Int)+2*e.f ≤ v) :
    mon e ∈ caps u v := by
  let m : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e.a,e.b,e.c,e.f]
  have hval (i : Fin 4) : m i = ![e.a,e.b,e.c,e.f] i := by simp [m]
  have hm : monomial m (1 : Geom) ∈ caps u v :=
    (monomial_mem_restrictSupport Geom).mpr (Or.inl (by simpa [hval] using And.intro h1 h2))
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
    MvPolynomial.C_1, one_mul] at hm
  simpa [hval,mon] using hm

theorem poly_caps {u v : Int} (xs : List Term)
    (h : xs.all (fun t => decide ((t.2.c : Int) + t.2.f ≤ u ∧ (t.2.c : Int) + 2*t.2.f ≤ v)) = true) :
    poly xs ∈ caps u v := by
  induction xs with
  | nil => exact zero_mem _
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp,hr⟩ := h
    obtain ⟨h1,h2⟩ := of_decide_eq_true hp
    exact add_mem (zsmul_mem (mon_caps t.2 h1 h2) _) (ih hr)

def Possible (a b c f r u v g : Int) : Prop :=
  signs a b c f r u v ∧ ∃ q : Form,
    q ∈ bandSpace (a+b+c+f).toNat (idx b c f) (idx b c f+r) (a+b+c+f).toNat ∧
    q ∈ caps (c+f+u) (c+2*f+v) ∧
    backShift q ∈ restrictWeightedOrder targetOrder (c+2*f+g).toNat ∧
    (encode q).degree = ((code a b c f).toNat : WithBot Nat)

theorem possible_mono {a b c f r u v g : Int}
    (h : signs a b c f r u v) (hg : g ≤ 0) :
    Possible a b c f r u v g := by
  let e : E := ⟨a.toNat,b.toNat,c.toNat,f.toNat⟩
  refine ⟨h,mon e, ?_, ?_, ?_, ?_⟩
  · unfold signs at h
    apply K1_13_1_1.monomial_band a.toNat b.toNat c.toNat f.toNat <;> first | omega | (unfold idx; omega)
  · unfold signs at h
    apply mon_caps <;> simp only [e] <;> omega
  · have h := (sound_monomial e).contact
    change backShift (mon e) ∈ restrictWeightedOrder targetOrder (c.toNat + 2 * f.toNat) at h
    exact restrictWeightedOrder_anti _ (by omega) h
  · unfold signs at h
    rw [encode_mon,Polynomial.degree_X_pow]
    exact congrArg (fun x : ℕ => (x : WithBot ℕ)) (by unfold e code key; simp only; omega)

theorem combine {a b c f r u v g A B C F R U V G : Int}
    (h : Possible a b c f r u v g) (k : Possible A B C F R U V G) :
    Possible (a+A) (b+B) (c+C) (f+F) (r+R) (u+U) (v+V) (g+G) := by
  obtain ⟨h,p,hp,hc,hp',hp''⟩ := h
  obtain ⟨k,q,hq,hd,hq',hq''⟩ := k
  unfold signs at h k
  refine ⟨by unfold signs; omega, p*q, ?_, ?_, ?_, ?_⟩
  · have t := bandSpace_mul hp hq
    unfold idx at t ⊢
    convert t using 2 <;> omega
  · convert caps_mul hc hd using 2 <;> omega
  · rw [map_mul]
    exact restrictWeightedOrder_anti _ (by omega) (mul_mem_restrictWeightedOrder hp' hq')
  · rw [map_mul,Polynomial.degree_mul,hp'',hq'']
    have eq : (code a b c f).toNat + (code A B C F).toNat =
        (code (a+A) (b+B) (c+C) (f+F)).toNat := by unfold code; omega
    exact congrArg (fun x : ℕ => (x : WithBot ℕ)) eq

private def left0 : List Term := [(1,⟨1,0,0,0⟩), (-1,⟨0,1,0,0⟩)]
private def right0 : List Term := [(1,⟨1,0,0,0⟩), (-1,⟨0,0,1,0⟩), (1,⟨0,0,0,1⟩)]

theorem row0 : Possible 1 0 0 0 1 0 0 1 := by
  refine ⟨by unfold signs; decide, poly left0, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left0) = poly right0 := by
      simp [left0,right0,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨1,0,0,0⟩) (v := key ⟨1,0,0,0⟩-1)
      [(-1,⟨0,1,0,0⟩)] (by decide +kernel) (by decide +kernel)

private def left1 : List Term := [(1,⟨1,0,0,0⟩), (-1,⟨0,1,0,0⟩), (1,⟨0,0,1,0⟩)]
private def right1 : List Term := [(1,⟨1,0,0,0⟩), (1,⟨0,0,0,1⟩)]

theorem row1 : Possible 1 0 0 0 2 1 1 2 := by
  refine ⟨by unfold signs; decide, poly left1, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left1) = poly right1 := by
      simp [left1,right1,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨1,0,0,0⟩) (v := key ⟨1,0,0,0⟩-1)
      [(-1,⟨0,1,0,0⟩), (1,⟨0,0,1,0⟩)] (by decide +kernel) (by decide +kernel)

private def left2 : List Term := [(1,⟨1,0,0,0⟩), (-1,⟨0,1,0,0⟩), (1,⟨0,0,1,0⟩), (-1,⟨0,0,0,1⟩)]
private def right2 : List Term := [(1,⟨1,0,0,0⟩)]

theorem row2 : Possible 1 0 0 0 3 1 2 3 := by
  refine ⟨by unfold signs; decide, poly left2, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left2) = poly right2 := by
      simp [left2,right2,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨1,0,0,0⟩) (v := key ⟨1,0,0,0⟩-1)
      [(-1,⟨0,1,0,0⟩), (1,⟨0,0,1,0⟩), (-1,⟨0,0,0,1⟩)] (by decide +kernel) (by decide +kernel)

private def left3 : List Term := [(1,⟨1,1,0,0⟩), (1,⟨1,0,1,0⟩), (-1,⟨0,2,0,0⟩)]
private def right3 : List Term := [(1,⟨1,1,0,0⟩), (1,⟨1,0,1,0⟩), (1,⟨0,1,0,1⟩), (-1,⟨0,0,2,0⟩), (1,⟨0,0,1,1⟩)]

theorem row3 : Possible 1 1 0 0 1 1 1 2 := by
  refine ⟨by unfold signs; decide, poly left3, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left3) = poly right3 := by
      simp [left3,right3,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨1,1,0,0⟩) (v := key ⟨1,1,0,0⟩-1)
      [(1,⟨1,0,1,0⟩), (-1,⟨0,2,0,0⟩)] (by decide +kernel) (by decide +kernel)

private def left4 : List Term := [(1,⟨1,1,0,0⟩), (-1,⟨0,2,0,0⟩), (-1,⟨1,0,0,1⟩), (1,⟨0,1,1,0⟩)]
private def right4 : List Term := [(1,⟨1,1,0,0⟩), (-1,⟨1,0,0,1⟩), (1,⟨0,0,1,1⟩), (-1,⟨0,0,0,2⟩)]

theorem row4 : Possible 1 1 0 0 2 1 2 3 := by
  refine ⟨by unfold signs; decide, poly left4, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left4) = poly right4 := by
      simp [left4,right4,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨1,1,0,0⟩) (v := key ⟨1,1,0,0⟩-1)
      [(-1,⟨0,2,0,0⟩), (-1,⟨1,0,0,1⟩), (1,⟨0,1,1,0⟩)] (by decide +kernel) (by decide +kernel)

private def left5 : List Term := [(1,⟨1,0,1,0⟩), (1,⟨1,0,0,1⟩), (-1,⟨0,1,1,0⟩), (-1,⟨0,1,0,1⟩), (1,⟨0,0,2,0⟩)]
private def right5 : List Term := [(1,⟨1,0,1,0⟩), (1,⟨1,0,0,1⟩), (1,⟨0,0,0,2⟩)]

theorem row5 : Possible 1 0 1 0 2 1 1 3 := by
  refine ⟨by unfold signs; decide, poly left5, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left5) = poly right5 := by
      simp [left5,right5,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨1,0,1,0⟩) (v := key ⟨1,0,1,0⟩-1)
      [(1,⟨1,0,0,1⟩), (-1,⟨0,1,1,0⟩), (-1,⟨0,1,0,1⟩), (1,⟨0,0,2,0⟩)] (by decide +kernel) (by decide +kernel)

private def left6 : List Term := [(1,⟨2,0,1,0⟩), (-1,⟨1,2,0,0⟩), (1,⟨2,0,0,1⟩), (-2,⟨1,1,1,0⟩), (1,⟨0,3,0,0⟩)]
private def right6 : List Term := [(1,⟨2,0,1,0⟩), (-1,⟨1,2,0,0⟩), (1,⟨2,0,0,1⟩), (2,⟨1,1,0,1⟩), (-2,⟨1,0,2,0⟩), (2,⟨1,0,0,2⟩), (-2,⟨0,1,1,1⟩), (1,⟨0,0,3,0⟩), (2,⟨0,1,0,2⟩), (-1,⟨0,0,2,1⟩), (-1,⟨0,0,1,2⟩), (1,⟨0,0,0,3⟩)]

theorem row6 : Possible 2 0 1 0 1 0 1 2 := by
  refine ⟨by unfold signs; decide, poly left6, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left6) = poly right6 := by
      simp [left6,right6,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨2,0,1,0⟩) (v := key ⟨2,0,1,0⟩-1)
      [(-1,⟨1,2,0,0⟩), (1,⟨2,0,0,1⟩), (-2,⟨1,1,1,0⟩), (1,⟨0,3,0,0⟩)] (by decide +kernel) (by decide +kernel)

private def left7 : List Term := [(1,⟨1,3,0,0⟩), (-1,⟨2,1,0,1⟩), (1,⟨2,0,2,0⟩), (1,⟨1,2,1,0⟩), (-1,⟨0,4,0,0⟩)]
private def right7 : List Term := [(1,⟨1,3,0,0⟩), (-1,⟨2,1,0,1⟩), (1,⟨2,0,2,0⟩), (1,⟨1,2,1,0⟩), (-2,⟨1,2,0,1⟩), (2,⟨1,1,2,0⟩), (2,⟨1,1,1,1⟩), (-2,⟨1,0,3,0⟩), (-2,⟨1,1,0,2⟩), (2,⟨1,0,2,1⟩), (3,⟨0,2,1,1⟩), (-2,⟨0,1,3,0⟩), (-2,⟨0,2,0,2⟩), (1,⟨0,1,2,1⟩), (1,⟨0,0,4,0⟩), (2,⟨0,1,1,2⟩), (-2,⟨0,0,3,1⟩), (-1,⟨0,1,0,3⟩), (1,⟨0,0,2,2⟩)]

theorem row7 : Possible 1 3 0 0 1 2 2 3 := by
  refine ⟨by unfold signs; decide, poly left7, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left7) = poly right7 := by
      simp [left7,right7,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨1,3,0,0⟩) (v := key ⟨1,3,0,0⟩-1)
      [(-1,⟨2,1,0,1⟩), (1,⟨2,0,2,0⟩), (1,⟨1,2,1,0⟩), (-1,⟨0,4,0,0⟩)] (by decide +kernel) (by decide +kernel)

private def left8 : List Term := [(1,⟨2,3,0,0⟩), (1,⟨3,0,2,0⟩), (1,⟨2,2,1,0⟩), (-2,⟨1,4,0,0⟩), (2,⟨3,0,1,1⟩), (-2,⟨2,2,0,1⟩), (-1,⟨2,1,2,0⟩), (1,⟨0,5,0,0⟩), (1,⟨3,0,0,2⟩), (-4,⟨2,1,1,1⟩), (2,⟨1,3,0,1⟩), (1,⟨2,0,3,0⟩), (1,⟨1,2,2,0⟩), (-1,⟨0,4,1,0⟩)]
private def right8 : List Term := [(1,⟨2,3,0,0⟩), (1,⟨3,0,2,0⟩), (1,⟨2,2,1,0⟩), (2,⟨3,0,1,1⟩), (-2,⟨2,2,0,1⟩), (2,⟨2,1,2,0⟩), (1,⟨3,0,0,2⟩), (2,⟨2,1,1,1⟩), (-2,⟨2,0,3,0⟩), (3,⟨2,1,0,2⟩), (-3,⟨2,0,2,1⟩), (4,⟨1,2,1,1⟩), (-2,⟨1,1,3,0⟩), (3,⟨2,0,1,2⟩), (-1,⟨1,2,0,2⟩), (1,⟨1,0,4,0⟩), (3,⟨2,0,0,3⟩), (-2,⟨1,1,1,2⟩), (2,⟨1,0,3,1⟩), (6,⟨1,1,0,3⟩), (-6,⟨1,0,2,2⟩), (1,⟨0,2,0,3⟩), (1,⟨0,1,2,2⟩), (-1,⟨0,0,4,1⟩), (3,⟨1,0,0,4⟩), (-4,⟨0,1,1,3⟩), (3,⟨0,0,3,2⟩), (3,⟨0,1,0,4⟩), (-2,⟨0,0,2,3⟩), (-1,⟨0,0,1,4⟩), (1,⟨0,0,0,5⟩)]

theorem row8 : Possible 2 3 0 0 3 3 4 6 := by
  refine ⟨by unfold signs; decide, poly left8, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left8) = poly right8 := by
      simp [left8,right8,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨2,3,0,0⟩) (v := key ⟨2,3,0,0⟩-1)
      [(1,⟨3,0,2,0⟩), (1,⟨2,2,1,0⟩), (-2,⟨1,4,0,0⟩), (2,⟨3,0,1,1⟩), (-2,⟨2,2,0,1⟩), (-1,⟨2,1,2,0⟩), (1,⟨0,5,0,0⟩), (1,⟨3,0,0,2⟩), (-4,⟨2,1,1,1⟩), (2,⟨1,3,0,1⟩), (1,⟨2,0,3,0⟩), (1,⟨1,2,2,0⟩), (-1,⟨0,4,1,0⟩)] (by decide +kernel) (by decide +kernel)

private def left9 : List Term := [(1,⟨2,1,0,1⟩), (-1,⟨2,0,2,0⟩), (1,⟨1,2,1,0⟩), (-1,⟨1,2,0,1⟩), (2,⟨1,1,2,0⟩), (-1,⟨0,3,1,0⟩)]
private def right9 : List Term := [(1,⟨2,1,0,1⟩), (-1,⟨2,0,2,0⟩), (1,⟨1,2,1,0⟩), (1,⟨1,2,0,1⟩), (-2,⟨1,1,1,1⟩), (2,⟨1,0,3,0⟩), (2,⟨1,1,0,2⟩), (-2,⟨1,0,2,1⟩), (1,⟨0,2,0,2⟩), (1,⟨0,1,2,1⟩), (-1,⟨0,0,4,0⟩), (-2,⟨0,1,1,2⟩), (2,⟨0,0,3,1⟩), (1,⟨0,1,0,3⟩), (-1,⟨0,0,2,2⟩)]

theorem row9 : Possible 2 1 0 1 1 1 0 2 := by
  refine ⟨by unfold signs; decide, poly left9, poly_band _ (by decide +kernel),
    poly_caps _ (by decide +kernel), ?_, ?_⟩
  · have he : backShift (poly left9) = poly right9 := by
      simp [left9,right9,poly,mon,backShift,valueForm,map_ofNat,zsmul_eq_mul]; ring
    rw [he]
    exact poly_order _ (by decide +kernel)
  · exact leading (e := ⟨2,1,0,1⟩) (v := key ⟨2,1,0,1⟩-1)
      [(-1,⟨2,0,2,0⟩), (1,⟨1,2,1,0⟩), (-1,⟨1,2,0,1⟩), (2,⟨1,1,2,0⟩), (-1,⟨0,3,1,0⟩)] (by decide +kernel) (by decide +kernel)

def built (x : TwinBudget.V) := Possible x.a x.b x.c x.f x.r x.u x.v x.g

theorem packed_row {a b c f r u v g : Int} (h : TwinCone.Fixed.good a b c f r u v g) :
    Possible a b c f r u v g := by
  refine TwinBudget.pack ⟨a,b,c,f,r,u,v,g⟩ h built ?_ ?_ ?_
  · exact possible_mono (by unfold signs; decide) (by decide)
  · intro x y hx hy
    exact combine hx hy
  · intro w hw
    simp only [TwinBudget.rays,List.forall_mem_cons,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    all_goals exact possible_mono (by unfold signs; decide) (by decide)

end Koala6978.Jet4.Row4Bank24000.PivotOpt24000
end
section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 900000
set_option Elab.async false
namespace Koala6978.Jet4.Row4Bank24000.PivotOpt24000
noncomputable section
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder)
open Contact83AnchorPivot82180 (E independent)
open K1_13_2 K1_13_2_2 MvPolynomial

open scoped BigOperators

def flag (i : BlockIndex24000) := initialFlag24000 (cap24000 i.1.val) i
def jet (e : JetExp) : E := ⟨e 0,e 1,e 2,e 3⟩
def room (e : JetExp) : Int := 13920-idx (e 1) (e 2) (e 3)
def limit (i : BlockIndex24000) (e : JetExp) : Int :=
  (flag i).order - e 2 - 2*e 3
def good (i : BlockIndex24000) (e : JetExp) : Prop :=
  TwinCone.Fixed.good (e 0) (e 1) (e 2) (e 3) (room e)
    (6049-e 2-e 3) (7679-e 2-2*e 3) (limit i e)

instance decGood (i : BlockIndex24000) (e : JetExp) : Decidable (good i e) := by
  unfold good
  infer_instance

theorem jet_degree (e : JetExp) :
    e.weight gradeWeight = e 0 + e 1 + e 2 + e 3 := by
  simp [gradeWeight,Finsupp.weight_eq_sum,Fin.sum_univ_four]

theorem jet_index (e : JetExp) :
    e.weight oldWeight = e 1+2*e 2+3*e 3 :=
  K1_13_1_1.jetIndex_formula e

theorem data {i : BlockIndex24000} {e : JetExp} (h : e ∈ fineColumns (flag i)) :
    e 0 + e 1 + e 2 + e 3 = min i.1.val (cap24000 i.1.val) ∧
    -(offset24000 i) ≤ idx (e 1) (e 2) (e 3) ∧
    idx (e 1) (e 2) (e 3) ≤ 13920 ∧ e 3 ≤ 3839 := by
  obtain ⟨hd,hlo,hhi,hz,_⟩ := mem_fineColumns.mp h
  rw [jet_degree] at hd
  rw [jet_index] at hlo hhi
  change ((e 0+e 1+e 2+e 3 : Nat) : Int) = (min i.1.val (cap24000 i.1.val) : Nat) at hd
  change -offset24000 i ≤ ((e 1+2*e 2+3*e 3 : Nat) : Int) at hlo
  change ((e 1+2*e 2+3*e 3 : Nat) : Int) ≤ 13920 at hhi
  change (e 3 : Int) ≤ 3839 at hz
  unfold idx
  omega

private theorem digits {d p q u v : Nat} (hu : u < d) (hv : v < d)
    (h : d*p+u=d*q+v) : p=q ∧ u=v := by
  have hp : p=q := by
    rcases lt_trichotomy p q with l|e|g
    · have ls := Nat.mul_le_mul_left d (show p+1 ≤ q from l)
      rw [Nat.mul_succ] at ls
      omega
    · exact e
    · have gs := Nat.mul_le_mul_left d (show q+1 ≤ p from g)
      rw [Nat.mul_succ] at gs
      omega
  subst q
  exact ⟨rfl,Nat.add_left_cancel h⟩

private theorem split_key (e : JetExp) :
    key (jet e) = 193794241*(3*e 0+2*e 1+e 2)+(13921*e 3+e 2) := by
  change 581382723*e 0 + 387588482*e 1 + 193794242*e 2 + 13921*e 3 = _
  ring

theorem jet_inj {i : BlockIndex24000} {e f : JetExp}
    (h : e ∈ fineColumns (flag i)) (k : f ∈ fineColumns (flag i))
    (q : key (jet e) = key (jet f)) : e=f := by
  obtain ⟨hd,_,hi,hf⟩ := data h
  obtain ⟨kd,_,ki,kf⟩ := data k
  unfold idx at hi ki
  rw [split_key,split_key] at q
  obtain ⟨h0,h1⟩ := digits (by omega) (by omega) q
  obtain ⟨h2,h3⟩ := digits (by omega) (by omega) h1
  clear q
  have h4 : e 0=f 0 := by omega
  have h5 : e 1=f 1 := by omega
  ext j
  fin_cases j
  · exact h4
  · exact h5
  · exact h3
  · exact h2

theorem good_kernel {i : BlockIndex24000}
    (e : ↑((fineColumns (flag i)).filter (good i))) :
    ∃ w : LinearMap.ker (fineContact (flag i)),
      (encode (w.val : Form)).degree = (key (jet e) : ℕ) := by
  obtain ⟨he,hg⟩ := Finset.mem_filter.mp e.property
  obtain ⟨hd,hl,_,_⟩ := data he
  have hp := packed_row hg
  obtain ⟨_,P,hband,hcaps,hord,hdegree⟩ := hp
  have hP : P ∈ fineSpace (flag i) := by
    intro t ht
    obtain ⟨htd,htl,htu,htf⟩ := (mem_restrictSupport_iff Geom).mp hband ht
    have cut := (mem_restrictSupport_iff Geom).mp hcaps ht
    simp only [Set.mem_setOf_eq] at cut
    refine ⟨?_,hl.trans htl,?_,?_,?_,?_⟩
    · change (t.weight gradeWeight : Int) = (min i.1.val (cap24000 i.1.val) : Nat)
      rw [jet_degree,← K1_13_1_1.degree_formula]
      omega
    · change (t.weight K1_13_1_1.jetIndex : Int) ≤ 13920
      unfold room at htu
      omega
    · change (t 3 : Int) ≤ 3839
      omega
    · omega
    · omega
  let q : fineSpace (flag i) := ⟨P,hP⟩
  have hz : q ∈ LinearMap.ker (fineContact (flag i)) := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    change backShift P ∈ restrictWeightedOrder targetOrder (flag i).order.toNat
    unfold limit at hord
    exact restrictWeightedOrder_anti _ (by omega) hord
  refine ⟨⟨q,hz⟩, ?_⟩
  change (encode P).degree = _
  rw [hdegree]
  apply congrArg (fun n : Nat => (n : WithBot Nat))
  unfold key code jet
  simp only [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
  all_goals omega

def bad (i : BlockIndex24000) : Finset JetExp :=
  (fineColumns (flag i)).filter (fun e => ¬ good i e)

theorem rank_le_bad (i : BlockIndex24000) :
    Module.finrank Geom (LinearMap.range (fineContact (flag i))) ≤ (bad i).card := by
  classical
  let S := (fineColumns (flag i)).filter (good i)
  let w : S → LinearMap.ker (fineContact (flag i)) :=
    fun e => Classical.choose (good_kernel e)
  let L : LinearMap.ker (fineContact (flag i)) →ₗ[Geom] Polynomial Geom :=
    encode.toLinearMap.comp ((fineSpace (flag i)).subtype.comp (LinearMap.ker _).subtype)
  have keyInj : Function.Injective (fun e : S => key (jet e)) := by
    intro p q hkey
    have hp := (Finset.mem_filter.mp p.property).1
    have hq := (Finset.mem_filter.mp q.property).1
    exact Subtype.ext (jet_inj hp hq hkey)
  have hind := independent L w (fun e => key (jet e)) keyInj
    (fun e => Classical.choose_spec (good_kernel e))
  have hdim := hind.fintype_card_le_finrank
  rw [Fintype.card_coe] at hdim
  have hnull := (fineContact (flag i)).finrank_range_add_finrank_ker
  rw [finrank_fineSpace] at hnull
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := fineColumns (flag i)) (good i)
  change S.card ≤ _ at hdim
  change S.card + (bad i).card = _ at hpartition
  omega

end
end Koala6978.Jet4.Row4Bank24000.PivotOpt24000
end
section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 60000
set_option Elab.async false
namespace Koala6978.Jet4.Row4Bank24000.PivotOpt24000
noncomputable section
open K1_13 (Geom)
open K1_13_2 K1_13_2_2 MvPolynomial
open TwinCone.Fixed (region)
open scoped BigOperators

def blockCost (i : BlockIndex24000) : ℕ := (bad i).card

/-- q,b,c,f,x live on both pieces. d is an extra coordinate only on the tail. -/
def base (q b c f x d : Int) : Prop :=
  0 ≤ q ∧ q ≤ 32160 ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ f ∧
  b+2*c+3*f ≤ 13920 ∧ c+f ≤ 6049 ∧ c+2*f ≤ 7679 ∧ b+c+f ≤ d ∧ 1 ≤ x ∧ x ≤ 23992-q+b+c+f

def inside (b c f x d : Int) : Prop :=
  TwinCone.Fixed.good (d-b-c-f) b c f (13920-b-2*c-3*f) (6049-c-f) (7679-c-2*f) x

abbrev Sheet := Sigma (fun _ : BlockIndex24000 => JetExp)
def entries (s : Finset BlockIndex24000) : Finset Sheet := s.sigma bad

theorem mem_entries {s : Finset BlockIndex24000} {i : BlockIndex24000} {e : JetExp}
    (h : (⟨i,e⟩ : Sheet) ∈ entries s) : e ∈ bad i := by
  unfold entries at h
  rw [Finset.mem_sigma] at h
  exact h.2

def path (q : Nat) (b c f x : Int) : List Int :=
  (q:Int) :: b :: c :: f :: x ::
    (if q < 27600 then [] else [(min q (cap24000 q) : Nat)])

theorem path_inj {q r : Nat} {b c f x b' c' f' x' : Int}
    (eq : path q b c f x = path r b' c' f' x') :
    q=r ∧ b=b' ∧ c=c' ∧ f=f' ∧ x=x' := by
  simp only [path,List.cons.injEq] at eq
  exact ⟨Int.ofNat_inj.mp eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩

def address (u : Sheet) : List Int :=
  path u.1.1.val (u.2 1) (u.2 2) (u.2 3) (limit u.1 u.2)

theorem coordinates {i : BlockIndex24000} {e : JetExp} (he : e ∈ bad i) :
    base i.1.val (e 1) (e 2) (e 3) (limit i e) (min i.1.val (cap24000 i.1.val) : Nat) ∧
    ¬ inside (e 1) (e 2) (e 3) (limit i e) (min i.1.val (cap24000 i.1.val) : Nat) := by
  obtain ⟨h,hg⟩ := Finset.mem_filter.mp he
  obtain ⟨hd,hl,hu,hz⟩ := data h
  have hm : ((min i.1.val (cap24000 i.1.val) : Nat) : Int) - e 1 - e 2 - e 3 = e 0 := by omega
  have hcuts := (mem_fineColumns.mp h).2.2.2.2
  change ¬ TwinCone.Fixed.good (e 0) (e 1) (e 2) (e 3) (room e)
    (6049-e 2-e 3) (7679-e 2-2*e 3) (limit i e) at hg
  constructor
  · have hr : 0 ≤ room e := by unfold room;omega
    have hx : 1 ≤ limit i e := by
      by_contra hn
      apply hg
      apply TwinCone.Fixed.good_floor (by unfold TwinCone.Fixed.signs; omega) (by omega)
    have hq := i.1.isLt
    change i.1.val < 32161 at hq
    have heq : limit i e = 23992 - (i.1.val : Int) - offset24000 i - e 2 - 2*e 3 := rfl
    unfold idx at hl hu
    unfold base
    omega
  · unfold inside
    rw [hm]
    unfold room idx at hg
    convert hg using 2 <;> omega

theorem path_mem {q : Nat} {b c f x : Int} (hq : q < 32161)
    (h : base q b c f x (min q (cap24000 q) : Nat) ∧
      ¬ inside b c f x (min q (cap24000 q) : Nat)) :
    region false (path q b c f x) ∧ ¬ region true (path q b c f x) := by
  by_cases h0 : q < 27600
  · have hd : min q (cap24000 q) = min q 13920 := by simp [cap24000,h0]
    rw [hd] at h
    have hb := h.1
    unfold base at hb
    simp only [path,h0,ite_true,region,TwinCone.Fixed.low,TwinCone.Fixed.high,
      or_false,TwinCone.Fixed.gate,Bool.false_eq_true,ite_false,ite_true,TwinCone.Fixed.signs]
    refine ⟨by omega,?_⟩
    intro hbad
    apply h.2
    have yes := hbad.2.2.2.2
    by_cases small : q ≤ 13920
    · rw [min_eq_left small]
      exact yes
    · rw [min_eq_right (by omega : 13920 ≤ q)]
      unfold inside
      exact TwinCone.Fixed.plateau (by omega) yes
  · have hd : 26*(q : Int)+25*(min q (cap24000 q) : Nat) ≤ 1041100 ∧
        1041100 ≤ 26*(q : Int)+25*(min q (cap24000 q) : Nat)+24 := by
      unfold cap24000
      split <;> omega
    have hb := h.1
    unfold base at hb
    simp only [path,h0,ite_false,region,TwinCone.Fixed.low,TwinCone.Fixed.high,
      false_or,Bool.false_eq_true,ite_true,TwinCone.Fixed.signs]
    exact ⟨by omega,fun hbad => h.2 hbad.2.2.2.2.2.2⟩

theorem address_mem {s : Finset BlockIndex24000} (u : Sheet) (hu : u ∈ entries s) :
    region false (address u) ∧ ¬ region true (address u) := by
  obtain ⟨i,e⟩ := u
  exact path_mem i.1.isLt (coordinates (mem_entries hu))

theorem address_inj (s : Finset BlockIndex24000) : Set.InjOn address (↑(entries s) : Set Sheet) := by
  rintro ⟨⟨q,i⟩,e⟩ hu ⟨⟨r,j⟩,f⟩ hv eq
  change (⟨(q,i),e⟩ : Sheet) ∈ entries s at hu
  change (⟨(r,j),f⟩ : Sheet) ∈ entries s at hv
  have he := (Finset.mem_filter.mp (mem_entries hu)).1
  have hf := (Finset.mem_filter.mp (mem_entries hv)).1
  have hge := (data he).1
  have hgf := (data hf).1
  change e 0+e 1+e 2+e 3 = min q.val (cap24000 q.val) at hge
  change f 0+f 1+f 2+f 3 = min r.val (cap24000 r.val) at hgf
  have same : q.val=r.val ∧ e 1=f 1 ∧ e 2=f 2 ∧ e 3=f 3 ∧
      (23992 - (q.val:Int) - ((i.val:Int)-13920) - e 2 - 2*e 3) =
      (23992 - (r.val:Int) - ((j.val:Int)-13920) - f 2 - 2*f 3) := by
    have h := path_inj (q := q.val) (r := r.val)
      (b := e 1) (b' := f 1) (c := e 2) (c' := f 2) (f := e 3) (f' := f 3)
      (x := limit (q,i) e) (x' := limit (r,j) f) eq
    exact ⟨h.1,Int.ofNat_inj.mp h.2.1,Int.ofNat_inj.mp h.2.2.1,
      Int.ofNat_inj.mp h.2.2.2.1,h.2.2.2.2⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := same
  have eq1 : q=r := Fin.ext h1
  have eq2 : i=j := Fin.ext (by omega)
  subst r
  subst j
  have ef : e=f := by
    have h0 : e 0=f 0 := by omega
    ext k
    fin_cases k
    · exact h0
    · exact h2
    · exact h3
    · exact h4
  subst f
  rfl


theorem partial_of_counts (s : Finset BlockIndex24000) :
    (∑ i ∈ s, blockCost i) ≤ 12412918905648594830 := by
  have bound : (entries s).card ≤ (TwinCone.Fixed.broad \ TwinCone.Fixed.kernel).card := by
    refine Finset.card_le_card_of_injOn address ?_ (address_inj s)
    intro u hu
    change u ∈ entries s at hu
    change address u ∈ TwinCone.Fixed.broad \ TwinCone.Fixed.kernel
    rw [Finset.mem_sdiff,TwinCone.Fixed.broad_mem,TwinCone.Fixed.kernel_mem]
    exact address_mem u hu
  rw [TwinCone.Fixed.debit,entries,Finset.card_sigma] at bound
  exact bound

theorem total_of_counts :
    (∑ i : BlockIndex24000, blockCost i) ≤ 12412918905648594830 :=
  partial_of_counts Finset.univ

end
end Koala6978.Jet4.Row4Bank24000.PivotOpt24000
end

namespace Koala6978.Jet4.Row4Bank24000.Double90
noncomputable section
open K1_13 (Geom)
open K1_13_2 K1_13_2_2
open PolynomialDifferential ReedSolomon.HiddenDerivative
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

def reduced : BlockIndex24000 → ℕ := PivotOpt24000.blockCost

theorem block_rank24000 (i : BlockIndex24000) :
    Module.finrank Geom (LinearMap.range (originBlock24000 (cap24000 i.1.val) i)) ≤ reduced i :=
  (origin_block_rank24000 _ i).trans
    ((Submodule.finrank_mono (taper_active_range_le24000 _ i)).trans
      (PivotOpt24000.rank_le_bad i))

theorem local_rank (x y : Geom) :
    Module.finrank Geom (LinearMap.range
      ((localConstraintAt 23992 x y).domRestrict (space24000 cap24000))) ≤
      ∑ i : BlockIndex24000, reduced i :=
  rank_le_of_blocks24000 cap24000_antitone x y reduced block_rank24000

theorem total_debit :
    (∑ i : BlockIndex24000, reduced i) ≤ 12412918905648594830 :=
  PivotOpt24000.total_of_counts

#print axioms total_debit
#print axioms local_rank
end
end Koala6978.Jet4.Row4Bank24000.Double90
