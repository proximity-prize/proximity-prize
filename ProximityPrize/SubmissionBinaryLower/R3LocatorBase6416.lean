import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
namespace ProximityPrize.SubmissionBinaryLower.R3Locator6416
open Polynomial B6401Params ProximityPrize.Benchmark
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000
local notation (priority := high) "X" => Polynomial.X
noncomputable abbrev liftB : BF64 →+* Fld := CompPoly.Extension.Ext.ofBaseRingHom _
def lin {R : Type*} [CommSemiring R] (f : BF64 →+* R) : List BF64 → R → R
  | [], _ => 0
  | c::cs, z => f c*z + lin f cs (z*z)
def blend (b : BF64) : BF64 → List BF64 → List BF64
  | last, [] => [last]
  | last, c::cs => (b*c+last)::blend b (c*c) cs
theorem addSq {R : Type*} [CommSemiring R] [CharP R 2] (x y : R) :
    (x+y)^2=x^2+y^2 := by simpa using add_pow_char x y 2
theorem lin_blend {R : Type*} [CommSemiring R] [CharP R 2] (f : BF64 →+* R)
    (b : BF64) (cs : List BF64) (last : BF64) (z : R) :
    lin f (blend b last cs) z = f last*z+f b*lin f cs z+(lin f cs z)^2 := by
  induction cs generalizing last z with
  | nil => simp [lin,blend]
  | cons c cs ih =>
    simp only [blend,lin,ih,map_add,map_mul,addSq]
    ring
theorem map_lin {R S : Type*} [CommSemiring R] [CommSemiring S]
    (g : R →+* S) (f : BF64 →+* R) (cs : List BF64) (z : R) :
    g (lin f cs z)=lin (g.comp f) cs (g z) := by
  induction cs generalizing z with
  | nil => simp [lin]
  | cons c cs ih => simp only [lin,map_add,map_mul,ih,RingHom.comp_apply]
noncomputable abbrev L (cs : List BF64) : Fld[X] := lin (C.comp liftB) cs X
theorem lstep (k : ℕ) (hs : k+1≤21) (cs : List BF64) (b : BF64)
    (h : subDomPoly k (by omega) = L cs)
    (value : lin (RingHom.id BF64) cs (BF64.ofBitVec (BitVec.ofNat 64 (2^k)))=b) :
    subDomPoly (k+1) hs = L (blend b 0 cs) := by
  let v := BF64.ofBitVec (BitVec.ofNat 64 (2^k))
  have vr : Polynomial.eval (liftB v) (L cs)=liftB b := by
    rw [←value]
    change (evalRingHom (liftB v)) (lin (C.comp liftB) cs X)=liftB (lin (RingHom.id BF64) cs v)
    rw [map_lin,map_lin]
    simp only [coe_evalRingHom,eval_X]
    congr 1
    ext a
    simp
  have a := subDomPoly_add_one k hs
  dsimp only at a
  rw [linearized_comp_add _ (subDomPoly_linearized_and_coeff1 k (by omega)).1,h] at a
  change subDomPoly (k+1) hs=L cs*(L cs+C ((L cs).eval (liftB v))) at a
  rw [a,vr]
  unfold L
  rw [lin_blend]
  simp only [map_zero,zero_mul,zero_add,RingHom.comp_apply]
  ring
theorem lzero : subDomPoly 0 (by decide) = L [1] := by
  have dom0 : BinaryIRSProfile.domain ⟨0,by decide⟩=0 := by
    change liftB (BF64.ofBitVec 0#64)=0
    exact liftB.map_zero
  unfold subDomPoly L
  change (∏ i : Fin 1, ((X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,_⟩)))=_
  rw [Fin.prod_univ_one]
  change (X:Fld[X])-C (BinaryIRSProfile.domain ⟨0,by decide⟩)=lin (C.comp liftB) [1] X
  rw [dom0]
  simp [lin]
def nth : List BF64 → ℕ → BF64
  | [], _ => 0
  | c::_, 0 => c
  | _::ls, i+1 => nth ls i
theorem linLow (ls : List BF64) (i n : ℕ) (lo : n<2^i) :
    (lin (C.comp liftB) ls (X^(2^i))).coeff n=0 := by
  induction ls generalizing i with
  | nil => simp [lin]
  | cons c cs ih =>
    have eq : (X^(2^i) * X^(2^i) : Fld[X])=X^(2^(i+1)) := by rw [←pow_add,pow_succ]; congr 1; omega
    have lt : n<2^(i+1) := by rw [pow_succ]; omega
    simp only [lin,eq,coeff_add,RingHom.comp_apply,coeff_C_mul_X_pow,if_neg (Nat.ne_of_lt lo),zero_add,ih (i+1) lt]
theorem linCoeff (ls : List BF64) (i j : ℕ) :
    (lin (C.comp liftB) ls (X^(2^i))).coeff (2^(i+j))=liftB (nth ls j) := by
  induction ls generalizing i j with
  | nil => simp [lin,nth]
  | cons c cs ih =>
    have eq : (X^(2^i) * X^(2^i) : Fld[X])=X^(2^(i+1)) := by rw [←pow_add,pow_succ]; congr 1; omega
    have lt : 2^i<2^(i+1) := pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega)
    cases j with
    | zero => simp [lin,eq,nth,linLow cs (i+1) (2^i) lt,coeff_C_mul_X_pow]
    | succ j =>
      have ne : 2^(i+(j+1)) ≠ 2^i := ne_of_gt (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega))
      simp only [lin,eq,coeff_add,RingHom.comp_apply,coeff_C_mul_X_pow,if_neg ne,zero_add,nth]
      rw [show i+(j+1)=i+1+j by omega,ih]

theorem evStep (c z sq r output : BF64) (cs : List BF64)
    (hz : z*z=sq) (rest : lin (RingHom.id BF64) cs sq=r) (hs : c*z+r=output) :
    lin (RingHom.id BF64) (c::cs) z=output := by
  simpa only [lin,RingHom.id_apply,hz,rest] using hs
theorem blendStep (b last c sq value : BF64) (cs dst : List BF64)
    (hv : b*c+last=value) (hs : c*c=sq) (rest : blend b sq cs=dst) :
    blend b last (c::cs)=value::dst := by simp only [blend,hs,hv,rest]
attribute [local irreducible] Ndom subDomPoly
def tab0 : List BF64 := [1]
theorem id0 : subDomPoly 0 (by decide)=L tab0 := lzero
end ProximityPrize.SubmissionBinaryLower.R3Locator6416
