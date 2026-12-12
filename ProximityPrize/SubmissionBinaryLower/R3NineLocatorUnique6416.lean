import ProximityPrize.SubmissionBinaryLower.R3NineLocatorGCD6416
namespace ProximityPrize.SubmissionBinaryLower.R3Locator6416
open Polynomial B6401Params ProximityPrize.Benchmark
local notation (priority := high) "X" => Polynomial.X
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
set_option Elab.async false
theorem lin_append_nine {F : Type*} [CommSemiring F] (f : BF64 →+* F) (xs ys : List BF64) (z : F) :
    lin f (xs++ys) z=lin f xs z + lin f ys (z^(2^xs.length)) := by
  induction xs generalizing z with
  | nil => simp [lin]
  | cons a xs ih =>
    simp only [List.cons_append,lin,List.length_cons,ih,Nat.pow_succ]
    have eq : (z*z)^(2^xs.length)=z^(2^xs.length*2) := by rw [mul_pow,pow_mul];ring
    rw [eq];ring
theorem lin_add_nine {F : Type*} [CommSemiring F] [CharP F 2] (f : BF64 →+* F) (xs : List BF64) (u v : F) :
    lin f xs (u+v)=lin f xs u + lin f xs v := by
  induction xs generalizing u v with
  | nil => simp [lin]
  | cons a xs ih =>
    have eq : (u+v)*(u+v)=u*u+v*v := by simpa only [sq] using addSq u v
    simp only [lin,eq,ih];ring
theorem lin_degree_nine (xs : List BF64) (i : ℕ) :
    (lin (C.comp liftB) xs (X^(2^i))).natDegree < 2^(i+xs.length) := by
  induction xs generalizing i with
  | nil => simp [lin]
  | cons a xs ih =>
    have pw : ((X:Fld[X])^(2^i))*X^(2^i)=X^(2^(i+1)) := by rw [←pow_add,pow_succ];congr 1;omega
    have lead := natDegree_mul_le (p:=C (liftB a)) (q:=(X:Fld[X])^(2^i))
    rw [natDegree_C,natDegree_X_pow,zero_add] at lead
    have aSmall : (2:ℕ)^i<2^(i+(xs.length+1)) := Nat.pow_lt_pow_right (by decide) (by omega)
    have tail := ih (i+1)
    rw [show i+1+xs.length=i+(xs.length+1) by omega] at tail
    simp only [List.length_cons,lin,pw,RingHom.comp_apply]
    exact (natDegree_add_le _ _).trans_lt (max_lt (lead.trans_lt aSmall) tail)
theorem eval_L_nine (xs : List BF64) (u : Fld) : (L xs).eval u=lin liftB xs u := by
  change (evalRingHom u) (lin (C.comp liftB) xs X)=_
  rw [map_lin]
  simp only [coe_evalRingHom,eval_X]
  have h : (evalRingHom u).comp (C.comp liftB)=liftB := by ext c;simp
  rw [h]
def nineHigh : List BF64 := [(BF64.ofBitVec 0x1470bb80d5899af#64),(BF64.ofBitVec 0xcae13fee7303b66b#64),(BF64.ofBitVec 0x78f2133006bd2ed8#64),(BF64.ofBitVec 0xe2b6511b9f9100c5#64),(BF64.ofBitVec 0x8b6bbf6fe1aa8b3e#64),(BF64.ofBitVec 0xdcc642072daeec7c#64),(BF64.ofBitVec 0x1738901e6edc6283#64),(BF64.ofBitVec 0x7841208c6a88ed24#64),(BF64.ofBitVec 0xceba108d363f63e#64),(BF64.ofBitVec 0xac2945c98e28485c#64),(BF64.ofBitVec 0x1#64)]
theorem nine_low_matches (n : ℕ) (small : n<2048) :
    (L tab21).coeff n=(L nineLow).coeff n := by
  have tab : tab21=nineLow++nineHigh := by decide +kernel
  unfold L
  rw [tab,lin_append_nine,coeff_add]
  have len : nineLow.length=11 := by decide +kernel
  rw [len,linLow nineHigh 11 n small,add_zero]
theorem nine_low_degree : (L nineLow).natDegree<2048 := by
  have d := lin_degree_nine nineLow 0
  have len : nineLow.length=11 := by decide +kernel
  change (lin (C.comp liftB) nineLow X).natDegree<2^11
  simpa only [len,Nat.zero_add,pow_zero,pow_one] using d
theorem nine_constant_slice (src a : Fld[X]) (β : Fld)
    (loc : (L tab21)*C β=src+a^(2^11)) (deg : src.natDegree<2048) :
    ∃ b : Fld, src=(L nineLow)*C β+C b := by
  let low := (L nineLow)*C β
  have ld : low.natDegree<2048 := by
    have le := natDegree_mul_le (p:=L nineLow) (q:=C β)
    rw [natDegree_C,add_zero] at le
    exact le.trans_lt nine_low_degree
  refine ⟨src.coeff 0-low.coeff 0,?_⟩
  apply Polynomial.ext
  intro n
  rcases n with _|n
  · change src.coeff 0=(low+C (src.coeff 0-low.coeff 0)).coeff 0
    rw [coeff_add,coeff_C_zero];ring
  · have pos : 0<n+1 := by omega
    rw [coeff_add,coeff_C,if_neg (by omega),add_zero]
    by_cases small : n+1<2048
    · have nd : ¬(2^11 ∣ n+1) := fun m => (by omega : ¬(2048≤n+1)) (Nat.le_of_dvd pos m)
      have ap : (a^(2^11)).coeff (n+1)=0 := by
        rw [←Polynomial.map_iterateFrobenius_expand 2 a 11,coeff_map,coeff_expand (by positivity),if_neg nd,map_zero]
      have e := congrArg (fun p : Fld[X] => p.coeff (n+1)) loc
      change ((L tab21)*C β).coeff (n+1)=(src+a^(2^11)).coeff (n+1) at e
      rw [coeff_add,ap,add_zero,coeff_mul_C,nine_low_matches _ small] at e
      rw [coeff_mul_C];exact e.symm
    · exact (coeff_eq_zero_of_natDegree_lt (by omega : src.natDegree<n+1)).trans
        (coeff_eq_zero_of_natDegree_lt (by omega : low.natDegree<n+1)).symm
theorem nine_unique_root (src a : Fld[X]) (β : Fld) (non : β≠0)
    (loc : (L tab21)*C β=src+a^(2^11)) (deg : src.natDegree<2048)
    (u v : Fld) (un : (L tab21).eval u=0) (vn : (L tab21).eval v=0)
    (au : a.eval u=0) (av : a.eval v=0) : u=v := by
  obtain ⟨b,eq⟩ := nine_constant_slice src a β loc deg
  have one (t : Fld) (tn : (L tab21).eval t=0) (ta : a.eval t=0) : (L nineLow).eval t*β+b=0 := by
    have h := congrArg (fun f : Fld[X] => f.eval t) loc
    change ((L tab21)*C β).eval t=(src+a^(2^11)).eval t at h
    rw [eq,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,tn,ta,zero_mul,zero_pow (by decide),add_zero] at h
    exact h.symm
  have lo : (L nineLow).eval u=(L nineLow).eval v := by
    apply mul_right_cancel₀ non
    linear_combination one u un au - one v vn av
  have zero (t : Fld) : t+t=0 := by linear_combination t*CharTwo.two_eq_zero (R:=Fld)
  have n := nine_common_root liftB (u+v) (by rw [lin_add_nine,←eval_L_nine,←eval_L_nine,un,vn,add_zero])
    (by rw [lin_add_nine,←eval_L_nine,←eval_L_nine,lo,zero])
  linear_combination n-zero v
end ProximityPrize.SubmissionBinaryLower.R3Locator6416
