import ProximityPrize.SubmissionBinaryLower.TerminalCycleNorm6437
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cycle

open Polynomial B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "F" => AlgebraicClosure K
local notation "jK" => (algebraMap K F)

private theorem solve_line {k : Type} [Field k] (a b c d x y z w : k) (an : a ≠ 0)
    (eq : c*z+d*w+(a*x+b*y)=0) :
    x = (-b/a)*y + (-c/a)*z + (-d/a)*w := by
  field_simp
  linear_combination eq

private theorem line_rise {k : Type} [Field k] [CharP k 2] (a b u v t : k)
    (an : a^2048 ≠ 0) (e : u*t^2+v*t + (a*t^2+b*t)^2048 = 0) :
    t^4096 = (-(b^2048)/a^2048)*t^2048 + (-u/a^2048)*t^2 + (-v/a^2048)*t := by
  apply solve_line _ _ _ _ _ _ _ _ an
  rw [show (2048:ℕ)=2^11 from rfl,add_pow_char_pow,mul_pow,mul_pow,←pow_mul] at e
  exact e

private theorem no_cycle (M L H W : K[X]) (c : K)
    (src : M = L + H^2048) (ld : L.natDegree = 1024) (md : M.natDegree = 2097152)
    (cut : W = H - C c * L) (wd : W.natDegree = 512)
    (roots : ∀ i, M.eval (BinaryIRSProfile.domain i) = 0)
    (hf : ∀ i, (M.coeff i)^(2^64) = M.coeff i)
    (hd : ∀ i, (BinaryIRSProfile.domain i)^(2^64) = BinaryIRSProfile.domain i)
    (u v : K) (eq : L = C u * W^2 + C v * W) : False := by
  have cn : c ≠ 0 := by
    intro z
    rw [z,map_zero,zero_mul,sub_zero] at cut
    have mh := natDegree_add_le L (H^2048)
    rw [←src,md,ld,natDegree_pow,←cut,wd] at mh
    omega
  have un : u ≠ 0 := by
    intro z
    rw [z,map_zero,zero_mul,zero_add] at eq
    have ub := natDegree_C_mul_le v W
    rw [←eq,ld,wd] at ub
    omega
  have cf := native_coeffs M L H src ld c (by rw [←cut,wd]) hf
  rw [←cut] at cf
  obtain ⟨δ,fix⟩ := fixed_values W cf hd
  let A := c*u
  let B := 1+c*v
  have an : A^2048 ≠ 0 := pow_ne_zero _ (mul_ne_zero cn un)
  refine terminal_cycle6437 W wd (-(B^2048)/A^2048) (-u/A^2048) (-v/A^2048) δ ?_ fix
  intro i
  let t := W.eval (BinaryIRSProfile.domain i)
  have val : L.eval (BinaryIRSProfile.domain i) = u*t^2+v*t := by
    rw [eq,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow]
  have is : H.eval (BinaryIRSProfile.domain i) = A*t^2+B*t := by
    have e : H = W + C c*L := by rw [cut,sub_add_cancel]
    rw [e,eval_add,eval_mul,eval_C,val]
    change t + c*(u*t^2+v*t) = (c*u)*t^2+(1+c*v)*t
    ring
  apply line_rise A B u v t an
  have h := roots i
  rw [src,eval_add,eval_pow,val,is] at h
  exact h

theorem cut (M L H : K[X]) (src : M = L + H^2048) (ld : L.natDegree = 1024)
    (md : M.natDegree = 2097152) (lin : IsLinearized M)
    (roots : ∀ i, M.eval (BinaryIRSProfile.domain i) = 0)
    (hf : ∀ i, (M.coeff i)^(2^64) = M.coeff i)
    (hd : ∀ i, (BinaryIRSProfile.domain i)^(2^64) = BinaryIRSProfile.domain i)
    (old : ∃ c : K, H - C c * L ≠ 0 ∧ (H - C c * L).natDegree ≤ 512) :
    ∃ U : K[X], U ≠ 0 ∧ U.natDegree ≤ 256 ∧ ∀ x : F,
      (H.map jK).eval x = 0 → (L.map jK).eval x = 0 → (U.map jK).eval x = 0 := by
  obtain ⟨c,wn,wd⟩ := old
  let W := H - C c * L
  have g := gaps M L H src ld lin c wd
  have wr (x : F) (hx : (H.map jK).eval x = 0) (lx : (L.map jK).eval x = 0) :
      (W.map jK).eval x = 0 := by
    simp only [W,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,hx,lx,mul_zero,sub_zero]
  by_cases lo : W.natDegree ≤ 256
  · exact ⟨W,wn,lo,wr⟩
  change W.natDegree ≤ 512 at wd
  have wd' : W.natDegree = 512 := by
    by_contra h
    exact (leadingCoeff_ne_zero.mpr wn) (g W.natDegree (Or.inl (by omega))).2.2
  have ws : (W^2).natDegree = 1024 := by rw [natDegree_pow,wd']
  have cn : W.coeff 512 ≠ 0 := by
    rw [←wd']; exact leadingCoeff_ne_zero.mpr wn
  have cn2 : (W^2).coeff 1024 ≠ 0 := by
    rw [←ws]; exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ wn)
  let u := L.coeff 1024 / (W^2).coeff 1024
  let v := (L.coeff 512 - u * (W^2).coeff 512) / W.coeff 512
  let U := L - C u * W^2 - C v * W
  have nz : U ≠ 0 := by
    intro hz
    have h : L = C u * W^2 + C v * W := by
      have p := sub_eq_zero.mp hz
      exact (sub_eq_iff_eq_add.mp p).trans (add_comm _ _)
    exact no_cycle M L H W c src ld md rfl wd' roots hf hd u v h
  refine ⟨U,nz,?_,?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    unfold U
    rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul]
    by_cases eq : i = 512
    · rw [eq,show v*W.coeff 512=L.coeff 512-u*(W^2).coeff 512 by
        exact div_mul_cancel₀ _ cn,sub_self]
    by_cases eq2 : i = 1024
    · rw [eq2,show u*(W^2).coeff 1024=L.coeff 1024 by exact div_mul_cancel₀ _ cn2,
        sub_self,coeff_eq_zero_of_natDegree_lt (show W.natDegree < 1024 by omega),
        mul_zero,sub_zero]
    by_cases up : 1024 < i
    · rw [coeff_eq_zero_of_natDegree_lt (show L.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show (W^2).natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show W.natDegree < i by omega),mul_zero,mul_zero,sub_zero,sub_zero]
    obtain ⟨a,b,e⟩ := g i (by omega)
    rw [a,b,e,mul_zero,mul_zero,sub_zero,sub_zero]
  · intro x hx lx
    simp only [U,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,eval_sub,eval_mul,eval_pow,
      wr x hx lx,lx,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cycle
