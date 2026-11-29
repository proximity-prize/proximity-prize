import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402PrimarySystem B6402HardFactor
open B6407HybridP64 (A linePow)
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X

theorem even_shape {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    f.F.coeff 1=monomial 4 ((f.F.coeff 1).coeff 4)+
      monomial 2 ((f.F.coeff 1).coeff 2)+C ((f.F.coeff 1).coeff 0) := by
  have hf2 : f.F.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by rw [f.slope]; decide)
  have dz : dXBi (0 : BiPoly R)=0 := by ext j; simp [coeff_dXBi]
  have df1 : (f.F.coeff 1).derivative=0 := by
    have h := congrArg (fun g : ContactPoly R => g.coeff 2) f.invariant
    simpa [coeff_contactDeriv,hf2,dz] using h
  have c1 := congrArg (fun p : BiPoly R => p.coeff 0) df1
  have c3 := congrArg (fun p : BiPoly R => p.coeff 2) df1
  have three : (3:R[X])=1 := by
    rw [show (3:R[X])=2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
  have odd₁ : (f.F.coeff 1).coeff 1=0 := by simpa [coeff_derivative] using c1
  have odd₃ : (f.F.coeff 1).coeff 3=0 := by
    simpa [coeff_derivative,three,CharTwo.two_eq_zero] using c3
  apply Polynomial.ext
  intro j
  by_cases h : 4<j
  · have hz : (f.F.coeff 1).coeff j=0 := coeff_eq_zero_of_natDegree_lt (f.quartic.symm ▸ h)
    rw [hz,coeff_add,coeff_add,coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply,
      if_neg (by omega : 4≠j),if_neg (by omega : 2≠j),coeff_C,if_neg (by omega : j≠0),zero_add,zero_add]
  · interval_cases j <;> simp [odd₁,odd₃]

private theorem shifted_constant {L : Type*} [Field L] (p : BiPoly (Polynomial L))
    (x : L) (y : L[X]) :
    (p.eval (C y)).comp (X+C (C x))=(lineShift p x y).coeff 0 := by
  change _=((p.comp (X+C (C y))).map (compRingHom (X+C (C x)))).coeff 0
  rw [coeff_map,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
  rfl

private theorem power_from_shift (p : R[X]) (x : K) (m : ℕ)
    (h : ∀ i<m,(p.comp (X+C (C x))).coeff i=0) :
    (X-C (C x))^m∣p := by
  obtain ⟨Q,hQ⟩ := X_pow_dvd_iff.mpr h
  refine ⟨Q.comp (X-C (C x)),?_⟩
  have hb := congrArg (fun f : R[X] => f.comp (X-C (C x))) hQ
  simp only [comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,sub_add_cancel,comp_X] at hb
  exact hb

theorem receiver_load {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    (X-C (C (BinaryIRSProfile.domain i)))^(2*f.k i-1)∣
      ((f.F.coeff 1).coeff 4)*(C (linePow u₀ u₁ q i))^4+
      ((f.F.coeff 1).coeff 2)*(C (linePow u₀ u₁ q i))^2+(f.F.coeff 1).coeff 0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  have ev : (f.F.coeff 1).eval (C y)=((f.F.coeff 1).coeff 4)*(C y)^4+
      ((f.F.coeff 1).coeff 2)*(C y)^2+(f.F.coeff 1).coeff 0 := by
    conv_lhs => rw [even_shape f]
    simp [eval_monomial,eval_add,eval_C]
  rw [←ev]
  apply power_from_shift
  intro j hj
  rw [shifted_constant]
  have e := (biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) x y f.fc (f.ord i)).2 j 0 (by omega)
  rwa [←f.eq] at e

private theorem comp_coeff₂ {L : Type*} [CommRing L] [CharP L 2] (a b c y : L) :
    ((monomial 4 a+monomial 2 b+C c).comp (X+C y)).coeff 2=b := by
  have sq : (X+C y)^2=(X: L[X])^2+(C y)^2 := add_pow_char _ _ 2
  have fourth : (X+C y)^4=(X: L[X])^4+(C y)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  simp only [←C_mul_X_pow_eq_monomial,add_comp,mul_comp,C_comp,pow_comp,X_comp,sq,fourth]
  simp [coeff_add,mul_add,coeff_C_mul,coeff_X_pow,←map_pow]

theorem receiver_middle {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (high : 2≤f.k i) :
    ((f.F.coeff 1).coeff 2).eval (C (BinaryIRSProfile.domain i))=0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  have e := (biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) x y f.fc (f.ord i)).2 0 2 (by omega)
  rw [←f.eq,lineShift_coeff_zero] at e
  have fe : evalXAt (f.F.coeff 1) x=
      monomial 4 (((f.F.coeff 1).coeff 4).eval (C x))+
      monomial 2 (((f.F.coeff 1).coeff 2).eval (C x))+C (((f.F.coeff 1).coeff 0).eval (C x)) := by
    conv_lhs => rw [even_shape f]
    simp [evalXAt,Polynomial.map_add,Polynomial.map_monomial,Polynomial.map_C]
  rw [fe,comp_coeff₂] at e
  exact e

theorem native_numerator_zero {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (d p : R[X]) (e : ℕ) (dd : d.natDegree≤e) (pd : p.natDegree≤wY+e)
    (sites : Finset I)
    (fit : ∀ i∈sites,p.eval (C (BinaryIRSProfile.domain i))=
      d.eval (C (BinaryIRSProfile.domain i))*linePow u₀ u₁ q i)
    (size : f.WF-(wY-1)+4*e<∑ i∈sites,min 3 (2*f.k i-1)) :
    numerator ((f.F.coeff 1).coeff 4) ((f.F.coeff 1).coeff 2) ((f.F.coeff 1).coeff 0) d p=0 := by
  let a := (f.F.coeff 1).coeff 4
  let b := (f.F.coeff 1).coeff 2
  let c := (f.F.coeff 1).coeff 0
  have dg (j : ℕ) : ((f.F.coeff 1).coeff j).natDegree≤f.WF-(wY-1+j*wY) := by
    by_cases hz : (f.F.coeff 1).coeff j=0
    · simp [hz]
    have hh := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 j _
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz)
    omega
  have aNz : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    have h := f.quartic
    rw [z,natDegree_zero] at h
    omega
  have hW : 5*wY-1≤f.WF := by
    have hw := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 4 a.natDegree
      (show a.coeff a.natDegree≠0 by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr aNz)
    omega
  have ea : wY-1+4*wY=5*wY-1 := by decide
  have eb : wY-1+2*wY=3*wY-1 := by decide
  have da : a.natDegree≤f.WF-(5*wY-1) := by rw [←ea]; exact dg 4
  have db : b.natDegree≤f.WF-(3*wY-1) := by rw [←eb]; exact dg 2
  have dc : c.natDegree≤f.WF-(wY-1) := by simpa only [zero_mul,add_zero] using dg 0
  have cap := numerator_degree a b c d p f.WF wY e (by decide) hW da db dc dd pd
  let x : I↪R := ⟨fun i => C (BinaryIRSProfile.domain i),Polynomial.C_injective.comp BinaryIRSProfile.domain.injective⟩
  have sep (i j : I) (ne : i≠j) : IsUnit (x i-x j) := by
    change IsUnit (C (BinaryIRSProfile.domain i)-C (BinaryIRSProfile.domain j))
    rw [←map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun k => ne (BinaryIRSProfile.domain.injective k)))).map Polynomial.C
  apply numerator_zero x sep a b c d p _ cap sites (fun i => min 3 (2*f.k i-1)) size
  intro i hi
  apply local_load a b c d p (x i) (linePow u₀ u₁ q i) _ (min_le_left _ _) (fit i hi)
  · exact (pow_dvd_pow _ (min_le_right _ _)).trans (receiver_load f i)
  · intro h
    exact receiver_middle f i (by omega)

theorem load_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι→ℕ) (blind : Finset ι) :
    3*((Finset.univ : Finset ι).filter fun i => 2≤k i).card+
      ((Finset.univ : Finset ι).filter fun i => k i=1).card ≤
    (∑ i∈Finset.univ\blind,min 3 (2*k i-1))+3*blind.card := by
  classical
  have eq (i : ι) : min 3 (2*k i-1)=(if 2≤k i then 3 else 0)+(if k i=1 then 1 else 0) := by
    split_ifs <;> omega
  have all : (∑ i : ι,min 3 (2*k i-1))=
      3*((Finset.univ : Finset ι).filter fun i => 2≤k i).card+
      ((Finset.univ : Finset ι).filter fun i => k i=1).card := by
    simp_rw [eq]
    simp [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]
  have total := Finset.sum_sdiff (s₁:=blind) (s₂:=(Finset.univ : Finset ι))
    (Finset.subset_univ blind) (f:=fun i => min 3 (2*k i-1))
  have bad := Finset.sum_le_sum (s:=blind) (fun i (_ : i∈blind) =>
    (min_le_left 3 (2*k i-1)))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at bad
  omega

theorem native_blind_zero {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (d p : R[X]) (e : ℕ) (dd : d.natDegree≤e) (pd : p.natDegree≤wY+e)
    (blind : Finset I)
    (fit : ∀ i∉blind,p.eval (C (BinaryIRSProfile.domain i))=
      d.eval (C (BinaryIRSProfile.domain i))*linePow u₀ u₁ q i)
    (size : f.WF-(wY-1)+4*e+3*blind.card<
      3*((Finset.univ : Finset I).filter fun i => 2≤f.k i).card+
      ((Finset.univ : Finset I).filter fun i => f.k i=1).card) :
    numerator ((f.F.coeff 1).coeff 4) ((f.F.coeff 1).coeff 2) ((f.F.coeff 1).coeff 0) d p=0 := by
  apply native_numerator_zero f d p e dd pd (Finset.univ\blind)
    (fun i hi => fit i (Finset.mem_sdiff.mp hi).2)
  exact Nat.lt_of_add_lt_add_right (size.trans_le (load_lower f.k blind))

end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
