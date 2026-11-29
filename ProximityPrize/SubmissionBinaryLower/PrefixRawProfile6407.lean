import ProximityPrize.SubmissionBinaryLower.PrefixExactOrder6407
import ProximityPrize.SubmissionBinaryLower.PrefixThirdNative6407
import ProximityPrize.SubmissionBinaryLower.PrefixUniformNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6402PrimarySystem B6407MixedRegular B6401FactorBound
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem shifted_fibre {M : Type*} [Field M] [CharP M 2] (p : BiPoly M) (x y : M) :
    residue (shiftBi x y p)=taylor y (p.map (evalRingHom x)) := by
  unfold residue shiftBi
  rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_map]
  have eq : (evalRingHom (0:M)).comp (compRingHom (C x+X))=evalRingHom x := by
    apply RingHom.ext
    intro q
    change (q.comp (C x+X)).eval 0=q.eval x
    simp [eval_comp]
  rw [eq]
  simp [taylor_apply,add_comm]

theorem third_native_pure (D : KerD45Data) (i : I) (three : D.k i=3)
    (ir : Irreducible (C D.f0+C D.f1*X : ContactPoly K)) :
    let sf := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let sh := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    OrdinaryOrder sh 5 ∧ ¬OrdinaryOrder sh 6 ∧ OrdinaryOrder (corrected sf sh) 7 := by
  intro sf sh
  have raw := D.local_biMult_f0_f1 i
  have h1 (a b : ℕ) (ab : a+b<5) : (sh.coeff b).coeff a=0 :=
    raw.2 a b (by rw [three]; exact ab)
  have f0 (a b : ℕ) (ab : a+b<5) : (sf.coeff b).coeff a=0 :=
    raw.1 a b (by rw [three]; exact ab)
  have hcap : sh.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  have fcap : sf.natDegree≤5 := (shift_degree _ _ _).le.trans D.f0_natDegree_le
  have zero : residue sh=0 := by
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sh.coeff j).eval 0=0
    by_cases jsmall : j<5
    · rw [←coeff_zero_eq_eval_zero,h1 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have hne : D.f1≠0 := by
    intro z
    have b := D.f1_natDegree_eq
    rw [z,natDegree_zero] at b
    omega
  have fs : residue sf≠0 := by
    intro e
    have both := primitive_finite_fibre D.f0 D.f1 hne ir (BinaryIRSProfile.domain i)
    have h := zero
    unfold sf at e
    unfold sh at h
    rw [shifted_fibre] at e h
    have ze := (taylorEquiv (D.y i)).injective (by simpa using e)
    have zh := (taylorEquiv (D.y i)).injective (by simpa using h)
    exact both.elim (fun v => v ze) (fun v => v zh)
  have sz : (sf.coeff 5).coeff 0≠0 := by
    intro s0
    apply fs
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sf.coeff j).eval 0=0
    by_cases h5 : j=5
    · rwa [h5,←coeff_zero_eq_eval_zero]
    by_cases under : j<5
    · rw [←coeff_zero_eq_eval_zero,f0 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  exact native_third_orders D i three sz

/-- At a positive native order the actual raw root has one of exactly
the two multiplicities used by the elementary nonuniform proof. -/
theorem raw_common_order (D : KerD45Data) (i : I)
    (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1))
    (pos : 0<D.k i) :
    let f := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let h := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    ∃ m, (m=2*D.k i-1 ∨ m=2*D.k i) ∧ OrdinaryOrder f m ∧ OrdinaryOrder h m ∧
      (¬OrdinaryOrder f (m+1) ∨ ¬OrdinaryOrder h (m+1)) := by
  intro f h
  have g := D.local_biMult_f0_f1 i
  have ff : OrdinaryOrder f (2*D.k i-1) := g.1
  have hh : OrdinaryOrder h (2*D.k i-1) := g.2
  have gshape : (∑ e,cC (D.f_coord e)*kerDBasisPoly e.val)=
      (C D.f0+C D.f1*X : ContactPoly K) := by
    rw [←shape,KerD45Data.F]
  by_cases v : OrdinaryOrder f (2*D.k i) ∧ OrdinaryOrder h (2*D.k i)
  · refine ⟨2*D.k i,Or.inr rfl,v.1,v.2,?_⟩
    by_contra! high
    exact exactContact (native_order_converse (BinaryIRSProfile.domain i) (D.y i)
      D.f_coord D.f0 D.f1 gshape high.1 high.2)
  · refine ⟨2*D.k i-1,Or.inl rfl,ff,hh,?_⟩
    have e : 2*D.k i-1+1=2*D.k i := by omega
    rwa [e,←not_and_or]

theorem zero_native_no_raw_root (D : KerD45Data) (i : I) (zero : D.k i=0)
    (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    ¬((residue (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)).eval 0=0 ∧
      (residue (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)).eval 0=0) := by
  rintro ⟨f,h⟩
  have gshape : (∑ e,cC (D.f_coord e)*kerDBasisPoly e.val)=
      (C D.f0+C D.f1*X : ContactPoly K) := by
    rw [←shape,KerD45Data.F]
  have fo := (shift_order_one_iff _ 0).mpr f
  have ho := (shift_order_one_iff _ 0).mpr h
  have z (p : BiPoly K) : shiftBi 0 0 p=p := by
    have e : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
      apply RingHom.ext
      intro q
      change q.comp (C (0:K)+X)=q
      simp
    unfold shiftBi
    rw [e,Polynomial.map_id]
    simp
  rw [z] at fo ho
  apply exactContact
  rw [zero]
  exact native_order_converse (BinaryIRSProfile.domain i) (D.y i)
    D.f_coord D.f0 D.f1 gshape fo ho

private theorem exact_constant_local {u : I→K} (f : Model u (fun _=>0) 1)
    (W : ℕ) (weight : W=f.WF) (fc : KerDIdx B6401Params.wY W 1→K)
    (shape : f.F=mapCPoly C (∑ e,cC (fc e)*kerDBasisPoly e.val))
    (x y : K) (k : ℕ) (exactOrd : ∃ a b,a+b=k ∧
      twCoeff (localized x (C y) f.fc) a b≠0) :
    ¬twOrdGE (∑ e,locC (fc e)*kerDLocalPoly x y e.val) (k+1) := by
  subst W
  intro high
  obtain ⟨a,b,ab,ne⟩ := exactOrd
  have q : (∑ e,cC (f.fc e)*kerDBasisPoly e.val)=
      mapCPoly C (∑ e,cC (fc e)*kerDBasisPoly e.val) := f.eq.symm.trans shape
  have e := local_constant_lift x y fc f.fc q
  unfold localized at ne
  rw [e] at ne
  simp only [twCoeff,mapCPoly,coeff_map,coe_mapRingHom] at ne
  have zero := high a b (by omega)
  unfold twCoeff at zero
  rw [zero,Polynomial.map_zero] at ne
  exact ne rfl

/-- The exact order of a constant scalar model is its native
constant-coefficient contact order. -/
theorem exact_contact_of_model {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (D : KerD45Data)
    (wd : D.W_F=f.WF) (fd : D.F=F₀) (kd : D.k=f.k) (yd : D.y=u) (i : I) :
    ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)
      (D.k i+1) := by
  apply exact_constant_local f D.W_F wd D.f_coord
  · rw [←KerD45Data.F,fd,lift]
    rfl
  · have y : B6402HybridP64.linePow u (fun _=>0) 1 i=C (D.y i) := by
      rw [yd]
      simp [B6402HybridP64.linePow]
    have e := f.exactOrd i
    rwa [←y,kd]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
