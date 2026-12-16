import ProximityPrize.SubmissionBinaryLower.LocatorIndependence6438
import ProximityPrize.SubmissionBinaryLower.TerminalLocator6422
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.LocatorData6438
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401Params B6407ExteriorNative B6422Locator B6407NativePlace
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "ψ" => algebraMap BF64 K
attribute [local irreducible] Ndom
private theorem frobenius_coeff (h : K[X]) (i j : ℕ) :
    (h^(2^j)).coeff (i * 2^j) = (h.coeff i)^(2^j) := by
  have eq : h = ∑ n ∈ h.support, monomial n (h.coeff n) := h.sum_monomial_eq.symm
  conv_lhs => rw [eq, sum_pow_char_pow, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [monomial_pow, coeff_monomial, Finsupp.single_eq_same]
  · intro n _ ni
    have ne : i * 2^j ≠ n * 2^j := fun z =>
      ni (Nat.eq_of_mul_eq_mul_right (by positivity) z.symm)
    rw [monomial_pow, coeff_monomial, Finsupp.single_eq_of_ne ne]
  · intro out
    rw [notMem_support_iff.mp out, monomial_zero_right, zero_pow (by positivity), coeff_zero]

theorem noSpan35 (M Zy J : K[X]) (c : K) (cn : c ≠ 0)
    (ag : Agreement M) (zd : Zy.natDegree ≤ 1024)
    (src : M * C c = Zy + J^(2^10)) (u v w : K) :
    J ≠ C u * Zy + C v * Zy^(2^1) + C w * Zy^(2^2) := by
  intro eq
  have lo (k : ℕ) (hk : k ≤ 6) : Zy.coeff (2^k) = ψ (entry coeffs k) * c := by
    have h := congrArg (fun p : K[X] => p.coeff (2^k)) src
    rw [coeff_mul_C,coeff_add,vanishing_between_powers _ 10 _ (by positivity)
      (Nat.pow_lt_pow_right (by decide) (by omega)),add_zero,ag k (by omega)] at h
    exact h.symm
  apply independent34 (u^(2^10)*c^(2^10)/c) (v^(2^10)*c^(2^11)/c) (w^(2^10)*c^(2^12)/c)
  intro i hi he
  have h := congrArg (fun p : K[X] => p.coeff (2^i * 2^10)) src
  have lt : Zy.natDegree < 2^i * 2^10 := by
    have h8 : 8 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    omega
  rw [coeff_mul_C,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,frobenius_coeff,
    ← pow_add,ag _ (by omega),eq,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul] at h
  have z (n : ℕ) (hn : n ≤ i) :
      (Zy^(2^n)).coeff (2^i) = (ψ (entry coeffs (i-n))*c)^(2^n) := by
    have a := frobenius_coeff Zy (2^(i-n)) n
    rw [← pow_add,Nat.sub_add_cancel hn,lo _ (by omega)] at a
    exact a
  rw [z 1 (by omega),z 2 (by omega),lo _ he,add_pow_char_pow,add_pow_char_pow] at h
  simp only [mul_pow, ← pow_mul, ← pow_add] at h
  rw [sqn_eq,sqn_eq,sqn_eq,map_pow,map_pow,map_pow]
  apply mul_right_cancel₀ cn
  rw [h,add_mul,add_mul]
  simp only [mul_right_comm (_ / c) _ c, div_mul_cancel₀ _ cn]
  ring

def Sparse35 (f : K[X]) : Prop := ∀ i, 0 < i → f.coeff i ≠ 0 → ∃ j : ℕ, i=2^j

theorem Sparse35.cut {f : K[X]} (hf : Sparse35 f) (n : ℕ)
    (d : f.natDegree ≤ 2^(n+1)) (z : f.coeff (2^(n+1)) = 0) : f.natDegree ≤ 2^n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  by_contra nz
  obtain ⟨k,rfl⟩ := hf i (by omega) nz
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ((le_natDegree_of_ne_zero nz).trans d)
  have h' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hi
  exact nz (by rw [show k=n+1 by omega,z])

theorem Sparse35.cancel {f g : K[X]} (hf : Sparse35 f) (hg : Sparse35 g)
    (n : ℕ) (df : f.natDegree ≤ 2^(n+1)) (dg : g.natDegree = 2^(n+1)) :
    ∃ a : K, Sparse35 (f-C a*g) ∧ (f-C a*g).natDegree ≤ 2^n := by
  let a := f.coeff (2^(n+1)) / g.coeff (2^(n+1))
  have sp : Sparse35 (f-C a*g) := by
    intro i hi nz
    rw [coeff_sub,coeff_C_mul] at nz
    by_cases h : f.coeff i = 0
    · exact hg _ hi (fun z => nz (by rw [z,h,mul_zero,sub_zero]))
    exact hf _ hi h
  refine ⟨a,sp,sp.cut n (natDegree_sub_le _ _ |>.trans (max_le df ?_)) ?_⟩
  · exact (natDegree_mul_le.trans (by rw [natDegree_C,dg,zero_add]))
  · have ne : g.coeff (2^(n+1)) ≠ 0 := by
      rw [← dg]
      exact leadingCoeff_ne_zero.mpr (fun h => by rw [h,natDegree_zero] at dg; exact (pow_ne_zero _ (by decide : (2:ℕ)≠0)) dg.symm)
    unfold a
    rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ ne,sub_self]

theorem Sparse35.pow2 {f : K[X]} (hf : Sparse35 f) (n : ℕ) : Sparse35 (f^(2^n)) := by
  intro i hi nz
  by_contra bad
  apply nz
  have eq : f = ∑ k ∈ f.support, monomial k (f.coeff k) := f.sum_monomial_eq.symm
  rw [eq,sum_pow_char_pow,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  have ne : i ≠ k*2^n := by
    intro e
    obtain ⟨t,ht⟩ := hf k (Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at e;omega)) (mem_support_iff.mp hk)
    exact bad ⟨t+n,by rw [pow_add,← ht,e]⟩
  rw [monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne ne]

theorem constant35 (M Zy J : K[X]) (c : K) (cn : c ≠ 0)
    (lin : IsLinearized M) (md : M.natDegree = 2^21)
    (ag : Agreement M) (zd : Zy.natDegree = 512 ∨ Zy.natDegree = 1024)
    (src : M * C c = Zy + J^(2^10)) :
    ∃ Q : K[X], J-Q*Zy ≠ 0 ∧ (J-Q*Zy).natDegree+254 ≤ Zy.natDegree := by
  have zl : Zy.natDegree ≤ 1024 := by omega
  have sz : Sparse35 Zy := by
    intro i hi nz
    have mt := le_natDegree_of_ne_zero nz
    by_cases eq : i = 1024
    · exact ⟨10,eq⟩
    have h := congrArg (fun p : K[X] => p.coeff i) src
    rw [coeff_mul_C,coeff_add,vanishing_between_powers _ 10 _ hi (by omega),add_zero] at h
    exact lin i (fun z => nz (by rw [← h,z,zero_mul]))
  have jr : J^(2^10) = M*C c - Zy := by rw [src,add_sub_cancel_left]
  have dj : J.natDegree ≤ 2^11 := by
    have h : (J^(2^10)).natDegree ≤ 2^21 := by
      rw [jr]
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by rw [natDegree_C,md];omega)) (by omega))
    rw [natDegree_pow] at h
    omega
  have sj : Sparse35 J := by
    intro i hi nz
    by_cases eq : i=1
    · exact ⟨0,eq⟩
    have h := congrArg (fun p : K[X] => p.coeff (i*2^10)) jr
    rw [frobenius_coeff,coeff_sub,coeff_mul_C,coeff_eq_zero_of_natDegree_lt
      (show Zy.natDegree < i*2^10 by omega),sub_zero] at h
    obtain ⟨k,hk⟩ := lin (i*2^10) (fun z => pow_ne_zero (2^10) nz (by rw [h,z,zero_mul]))
    have le : 10 ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
    exact ⟨k-10,Nat.eq_of_mul_eq_mul_right (by decide : 0 < (2:ℕ)^10)
      (by rw [hk,← pow_add,Nat.sub_add_cancel le])⟩
  have ne (u v w : K) :
      J-(C u+C v*Zy+C w*Zy^3)*Zy ≠ 0 := by
    intro h
    apply noSpan35 M Zy J c cn ag zl src u v w
    rw [sub_eq_zero.mp h]
    ring
  rcases zd with dz|dz
  · obtain ⟨w,s1,d1⟩ := sj.cancel (sz.pow2 2) 10 dj (by rw [natDegree_pow,dz]; decide)
    obtain ⟨v,s2,d2⟩ := s1.cancel (sz.pow2 1) 9 d1 (by rw [natDegree_pow,dz]; decide)
    obtain ⟨u,_,d3⟩ := s2.cancel sz 8 d2 dz
    refine ⟨_,ne u v w,?_⟩
    rw [show J-(C u+C v*Zy+C w*Zy^3)*Zy =
      J-C w*Zy^(2^2)-C v*Zy^(2^1)-C u*Zy by ring]
    omega
  · obtain ⟨v,s1,d1⟩ := sj.cancel (sz.pow2 1) 10 dj (by rw [natDegree_pow,dz]; decide)
    obtain ⟨u,_,d2⟩ := s1.cancel sz 9 d1 dz
    refine ⟨_,ne u v 0,?_⟩
    rw [map_zero,show J-(C u+C v*Zy+0*Zy^3)*Zy = J-C v*Zy^(2^1)-C u*Zy by ring]
    omega
theorem split35 (M lo up : K[X]) (lin : IsLinearized M)
    (md : M.natDegree = 2^21) (ld : lo.natDegree = 512)
    (sp : M=lo+up^(2^10)) :
    Sparse35 lo ∧ Sparse35 up ∧ up.natDegree ≤ 2048 := by
  have eq : up^(2^10)=M-lo := by rw [sp,add_sub_cancel_left]
  refine ⟨?_,?_,?_⟩
  · intro i hi nz
    have l := le_natDegree_of_ne_zero nz
    apply lin
    rw [sp,coeff_add,vanishing_between_powers _ 10 _ hi (by omega),add_zero]
    exact nz
  · intro i hi nz
    have h := frobenius_coeff up i 10
    rw [eq,coeff_sub,coeff_eq_zero_of_natDegree_lt (show lo.natDegree < i*2^10 by omega),sub_zero] at h
    obtain ⟨k,hk⟩ := lin (i*2^10) (by rw [h]; exact pow_ne_zero _ nz)
    have le : 10 ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
    exact ⟨k-10,Nat.eq_of_mul_eq_mul_right (by decide : 0 < (2:ℕ)^10)
      (by rw [hk,← pow_add,Nat.sub_add_cancel le])⟩
  · have d := natDegree_sub_le M lo
    rw [← eq,natDegree_pow] at d
    omega

theorem sparseX35 (n : ℕ) : Sparse35 (Polynomial.X^(2^n)) := by
  intro i _ h
  rw [coeff_X_pow] at h
  split at h
  · exact ⟨n,by omega⟩
  · contradiction

theorem affine35 (e : K[X]) (h : e.natDegree ≤ 1) :
    ∃ m n : K, e^(2^10) = C m * Polynomial.X^1024 + C n ∧ (e.natDegree=1 → m≠0) := by
  have form : e = C (e.coeff 1)*Polynomial.X+C (e.coeff 0) := by
    ext i
    rw [coeff_add,coeff_C_mul,coeff_X,coeff_C]
    by_cases h0 : i=0
    · simp [h0]
    by_cases h1 : i=1
    · simp [h1]
    rw [coeff_eq_zero_of_natDegree_lt (show e.natDegree < i by omega)]
    simp [h0,h1,Ne.symm h0,Ne.symm h1]
  refine ⟨(e.coeff 1)^(2^10),(e.coeff 0)^(2^10),?_,?_⟩
  · conv_lhs => rw [form,add_pow_char_pow,mul_pow]
    rw [map_pow C,map_pow C]; rfl
  · intro d
    apply pow_ne_zero
    rw [← d]
    exact leadingCoeff_ne_zero.mpr (fun z => by rw [z,natDegree_zero] at d; contradiction)

theorem linear35 (lo up e F J Zy : K[X])
    (sl : Sparse35 lo) (su : Sparse35 up) (dl : lo.natDegree=512) (du : up.natDegree ≤ 2048)
    (de : e.natDegree=1) (df : F.natDegree ≤ 1) (cop : ¬ e ∣ J)
    (jf : J=F+up*e) (src : Zy=lo*e^(2^10)+F^(2^10)) :
    ∃ Q : K[X], J-Q*Zy ≠ 0 ∧ (J-Q*Zy).natDegree ≤ 1281 := by
  let W : K[X] := Polynomial.X^1024
  have dw : W.natDegree = 1024 := natDegree_X_pow _
  obtain ⟨m,n,em,mn⟩ := affine35 e de.le
  obtain ⟨k,l,fk,_⟩ := affine35 F df
  have sn := mn de
  have d2 : (lo^(2^1)).natDegree = 1024 := by rw [natDegree_pow,dl]; decide
  obtain ⟨d,sd,dd⟩ := (sl.pow2 1).cancel (sparseX35 10) 9 d2.le (natDegree_X_pow _)
  obtain ⟨g,_,dr⟩ := sd.cancel sl 8 dd dl
  have dn : d ≠ 0 := by
    intro z
    rw [z,map_zero,zero_mul,sub_zero,d2] at dd
    omega
  obtain ⟨h,_,dh⟩ := su.cancel (sparseX35 11) 10 du (natDegree_X_pow _)
  let a := h/(m*d)
  let b := -(a*k+a*m*g)/m
  have ha : C a*C m*C d = (C h : K[X]) := by
    rw [← map_mul,← map_mul,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero sn dn)]
  have hb : C b*C m = -(C a*C k+C a*C m*C g : K[X]) := by
    unfold b
    rw [← map_mul,div_mul_cancel₀ _ sn,map_neg,map_add,map_mul,map_mul,map_mul]
  let rem := lo^(2^1)-C d*W-C g*lo
  let R₁ := up-C h*W^2
  let R₂ := C a*C m*rem+C b*C k
  let R₃ := (C a*lo+C b)*(C n*lo+C l)
  refine ⟨e*(C a*lo+C b),fun eq => cop ⟨(C a*lo+C b)*Zy,by rw [sub_eq_zero.mp eq,mul_assoc]⟩,?_⟩
  have idn : J-e*(C a*lo+C b)*Zy = F+e*(R₁-W*R₂-R₃) := by
    rw [jf,src,em,fk]
    unfold R₁ R₂ R₃ rem W
    linear_combination -(e*Polynomial.X^2048)*ha - (e*lo*Polynomial.X^1024)*hb
  have dR₁ : R₁.natDegree ≤ 1024 := by
    unfold R₁ W
    rw [← pow_mul]
    exact dh
  have dR₂ : R₂.natDegree ≤ 256 := by
    have dr' : rem.natDegree ≤ 256 := dr
    unfold R₂
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [← map_mul]
      exact natDegree_mul_le.trans (by rw [natDegree_C];omega)
    · rw [← map_mul,natDegree_C]; decide
  have sm (x y : K) : (C x*lo+C y).natDegree ≤ 512 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,dl])) (by rw [natDegree_C];decide)
  have dR₃ : R₃.natDegree ≤ 1024 := natDegree_mul_le.trans (Nat.add_le_add (sm a b) (sm n l))
  have dW : (W*R₂).natDegree ≤ 1280 := natDegree_mul_le.trans (by omega)
  have dsub : (R₁-W*R₂-R₃).natDegree ≤ 1280 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (by omega)) (by omega))
  rw [idn]
  exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
end ProximityPrize.SubmissionBinaryLower.LocatorData6438
