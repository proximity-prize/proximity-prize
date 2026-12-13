import ProximityPrize.SubmissionBinaryLower.LocatorBezout6438
import ProximityPrize.SubmissionBinaryLower.TerminalLocator6422
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.LocatorData6438
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401Params B6407ExteriorNative B6422Locator B6407NativePlace
set_option maxHeartbeats 350000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
variable {L : Type*} [Field L] [CharP L 2] (ι : K →+* L)
local notation "ψ" => RingHom.comp ι (algebraMap BF64 K)
attribute [local irreducible] Ndom

theorem difference31 (p : K[X]) (n : ℕ) (c : K) (cn : c ≠ 0)
    (lin : ∀ i : ℕ, p.coeff i ≠ 0 → i ≠ 0 → ∃ j : ℕ, i = 2^j)
    (deg : p.natDegree < 2^n)
    (ag : ∀ j : ℕ, j < n → p.coeff (2^j) = (algebraMap BF64 K) (entry coeffs j) * c)
    (x y : L) (h : (p.map ι).eval x = (p.map ι).eval y) :
    linVal ψ coeffs n (x-y) = 0 := by
  classical
  have pm : StrictMono (fun j : ℕ => (2:ℕ)^j) :=
    fun _ _ hh => Nat.pow_lt_pow_right (by decide) hh
  let s := (Finset.range n).image (fun j : ℕ => (2:ℕ)^j)
  have nz : 0 ∉ s := by
    intro he
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
    exact (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hk
  have incl : p.support ⊆ insert 0 s := by
    intro i hi
    by_cases z : i=0
    · simp [z]
    have ne := mem_support_iff.mp hi
    obtain ⟨k,rfl⟩ := lin i ne z
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨k,Finset.mem_range.mpr (pm.lt_iff_lt.mp ((le_natDegree_of_ne_zero ne).trans_lt deg)),rfl⟩)
  have form (u : L) : (p.map ι).eval u = ι (p.coeff 0) + ι c * linVal ψ coeffs n u := by
    rw [eval_map,eval₂_eq_sum,Polynomial.sum_def,Finset.sum_subset incl]
    · rw [Finset.sum_insert nz,pow_zero,mul_one]
      unfold s linVal
      rw [Finset.sum_image pm.injective.injOn,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [ag k (Finset.mem_range.mp hk),map_mul,RingHom.comp_apply]
      rw [mul_comm _ (ι c),mul_assoc]
    · intro i _ no
      rw [notMem_support_iff.mp no,map_zero,zero_mul]
  rw [form,form] at h
  have e := mul_left_cancel₀ (show ι c ≠ 0 from (map_ne_zero_iff ι ι.injective).mpr cn) (add_left_cancel h)
  unfold linVal at e ⊢
  rw [← sub_eq_zero.mpr e,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_pow_char_pow,mul_sub]

theorem separate31 (M Zy J : K[X]) (c : K) (cn : c ≠ 0)
    (lin : IsLinearized M) (deg : M.natDegree = 2^21) (ag : Agreement M)
    (dy : Zy.natDegree ≤ 1024) (src : M * C c = Zy + J^(2^11))
    (x y : L) (hx : (Zy.map ι).eval x = 0) (hy : (Zy.map ι).eval y = 0)
    (jx : (J.map ι).eval x = 0) (jy : (J.map ι).eval y = 0) : x = y := by
  have hcoef (i : ℕ) (hi : 0 < i) (hlt : i < 2^11) : Zy.coeff i = M.coeff i * c := by
    have a := congrArg (fun p : K[X] => p.coeff i) src
    rw [coeff_mul_C,coeff_add,vanishing_between_powers J 11 i hi hlt,add_zero] at a
    exact a.symm
  apply sub_eq_zero.mp
  apply common_zero ψ
  · refine difference31 ι Zy 11 c cn ?_ (by omega) ?_ x y (hx.trans hy.symm)
    · intro i nz ne
      have := le_natDegree_of_ne_zero nz
      rw [hcoef i (by omega) (by omega)] at nz
      exact lin i (left_ne_zero_of_mul nz)
    · intro j hj
      rw [hcoef _ (by positivity) (Nat.pow_lt_pow_right (by decide) hj),ag j (by omega)]
  · refine difference31 ι M 22 1 one_ne_zero (fun i h _ => lin i h) (by omega) ?_ x y ?_
    · intro j hj
      rw [mul_one,ag j (by omega)]
    · have f (z : L) (a : (Zy.map ι).eval z = 0) (b : (J.map ι).eval z = 0) :
          (M.map ι).eval z = 0 := by
        have e := congrArg (fun p : K[X] => (p.map ι).eval z) src
        simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_add,Polynomial.map_pow,
          eval_mul,eval_C,eval_add,eval_pow,a,b,zero_pow (by positivity : (2:ℕ)^11 ≠ 0),add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right ((map_ne_zero_iff ι ι.injective).mpr cn)
      exact (f x hx jx).trans (f y hy jy).symm

theorem unique_joint31 (Zy J e : K[X]) (γ : K)
    (de : e.natDegree = 0) (en : e ≠ 0) (dy : Zy.natDegree = 1024)
    (src : Ndom * e^2048 = C γ * Zy + J^2048)
    (x y : L) (hx : (Zy.map ι).eval x = 0) (hy : (Zy.map ι).eval y = 0)
    (jx : (J.map ι).eval x = 0) (jy : (J.map ι).eval y = 0) : x = y := by
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp de
  have bn : b ≠ 0 := fun h => en (by rw [← hb,h,map_zero])
  rw [← hb,← map_pow] at src
  have lin : IsLinearized Ndom := Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  exact separate31 ι Ndom (C γ * Zy) J (b^2048) (pow_ne_zero _ bn) lin locator_degree
    coeff_bridge ((natDegree_C_mul_le _ _).trans dy.le) src x y
    (by rw [Polynomial.map_mul,eval_mul,hx,mul_zero])
    (by rw [Polynomial.map_mul,eval_mul,hy,mul_zero]) jx jy
end ProximityPrize.SubmissionBinaryLower.LocatorData6438
