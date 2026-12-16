import ProximityPrize.SubmissionBinaryLower.NativeCompanionDegrees48
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.NativeCrossBridge6430
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanionPlaces6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 6200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
/-- Companion bound on the native signed degrees before selecting an interpolation plan. -/
theorem native_companion_bound6430 {D : KerD45Data}
    (s : KerD45Syzygy D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Φn : A.secondPhi B≠0)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100)
    (gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ))
    (short46 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 301115000+1195*(D.n3:ℤ))
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  286057*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2501795*(D.n0:ℤ)+1250811*(D.n1:ℤ)-
      1061750*(D.n3:ℤ)-56231*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
  282679*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
      1104114*(D.n3:ℤ)-63521*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
  267457*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2156902*(D.n0:ℤ)+1078262*(D.n1:ℤ)-
      1072722*(D.n3:ℤ)-131563*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+60*(B6407H16Total.nativeExceptional D:ℤ) ∨
  277321*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2418971*(D.n0:ℤ)+1209370*(D.n1:ℤ)-
      1148532*(D.n3:ℤ)-81618*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+124*(B6407H16Total.nativeExceptional D:ℤ) ∨
  286424*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2557810*(D.n0:ℤ)+1278825*(D.n1:ℤ)-
      1148120*(D.n3:ℤ)-59318*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
  280374*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2468949*(D.n0:ℤ)+1234373*(D.n1:ℤ)-
      1135797*(D.n3:ℤ)-71136*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+141*(B6407H16Total.nativeExceptional D:ℤ) ∨
  286155*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2548253*(D.n0:ℤ)+1274035*(D.n1:ℤ)-
      1122040*(D.n3:ℤ)-57958*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+167*(B6407H16Total.nativeExceptional D:ℤ) ∨
  286530*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2557551*(D.n0:ℤ)+1278677*(D.n1:ℤ)-
      1131422*(D.n3:ℤ)-58328*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+34683*(B6407H16Total.nativeExceptional D:ℤ) ∨
  287092*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2559488*(D.n0:ℤ)+1279636*(D.n1:ℤ)-
      1152883*(D.n3:ℤ)-56308*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+54093*(B6407H16Total.nativeExceptional D:ℤ) ∨
  274199*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2355499*(D.n0:ℤ)+1177617*(D.n1:ℤ)-
      1136653*(D.n3:ℤ)-94010*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+107*(B6407H16Total.nativeExceptional D:ℤ) := by
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q*nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s)-wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  let d₂ := spatialDegree B.next
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let pole : ℤ := A.secondPhiPoleDegree B
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874≤ D.W_F := by
    have h := D.hWF_lo
    change 5242875≤ D.W_F+1 at h
    omega
  have w : (wY:ℤ)=1048575 := by decide
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd≠0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀≠0 := mul_ne_zero (nz _ qn) uN
  have phiCap : 2*φ+ε+3≤2*t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold t
    omega
  have kcap : k+ε+5≤2*t := by
    have h := native_wronskian_quotient_cap s kN p2 q2 r2
    change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
    unfold t
    omega
  have fdeg : φ=d₁+2*dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := nz _ A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a≤ t := by
    have e := D.natDegree_gj_le 2
    change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
    unfold a t
    omega
  have hCap : h+2≤ t := by
    have e := D.natDegree_gj_le 1
    change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
    unfold h t
    omega
  have ⟨Rn,Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
  have Rlo' : 524288+4*(D.n3:ℤ)≤ρ+k+3*l := Rlo
  have poleLower : -spatialDegree (A.secondPhi B)≤ pole := by
    let Φ := extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
    rw [←spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
    change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)≤
      ((ratModel Φ).denom.natDegree:ℤ)
    have n0 : 0≤((ratModel Φ).num.natDegree:ℤ) := by positivity
    linarith only [n0]
  have poleBudget : 2097152-NativeAlphaData.bound4 D s-4*dz≤4*pole := by
    have h := A.second_phi_infinity B Tn Φn norm
    change 2097152-NativeAlphaData.bound4 D s-4*dz≤ -4*spatialDegree (A.secondPhi B) at h
    linarith only [h,poleLower]
  have degreeBudget : 4*dz+2*d₂≤ d₁ := A.second_layer_degree_lower B
  have loss : (1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r) := by
    unfold e E₀
    rw [spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
    ring
  have finite := native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
    norm width cap primitive
  have polar : (e ≤ k ∨ e ≤ 2*a+4*ρ) ∧ (2*a+4*ρ≤ k ∨ 2*a+4*ρ≤ e) := by
    let b := planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
    have cn' := nz _ (C_ne_zero.mpr locator_structure.2.1)
    have an := nz _ D.g2_ne_zero
    have rel : E₀=Kd+b := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have bdeg : spatialDegree b=2*a+4*ρ := by
      unfold b
      rw [spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
        spatialDegree_mul cn' (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
        spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
      push_cast
      simp only [a,ρ,zero_add]
    have hd := spatialDegree_add_le (rel ▸ EN)
    rw [←rel,bdeg] at hd
    have bn' : b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
    have rev : b=E₀+Kd := by
      rw [rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have hr:=spatialDegree_add_le (rev ▸ bn')
    rw [←rev,bdeg] at hr
    exact ⟨le_max_iff.mp hd, (le_max_iff.mp hr).symm⟩
  have comp := native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
  have zCap : z ≤ a := by
    obtain ⟨g,gn,_,fact⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    have hdn : B6407ScaledShearPullback.denominator (D.gj 2) ≠ 0 :=
      fun h => D.g2_ne_zero (by simpa [h] using fact.symm)
    have hd := congrArg Polynomial.natDegree fact
    rw [Polynomial.natDegree_mul gn hdn] at hd
    unfold z
    unfold a
    omega
  have qcap : 2*φ+1≤ a+h := by
    have dep : (D.gj 2*D.gj 1).derivative≠0 := by rw [←q2]; exact pow_ne_zero _ qn
    have deg := natDegree_derivative_lt (fun z => dep (derivative_of_natDegree_zero z))
    rw [←q2,natDegree_pow,natDegree_mul D.g2_ne_zero bn] at deg
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold a h
    omega
  have extra : (1048576+φ)-e+2*pole+d₁-2*d₂≤3*k+10*l-12*(D.n3:ℤ)+a-z := by
    rw [loss]
    exact finite.2.1
  have total := Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive
  have od := congrArg spatialDegree B.odd_eq
  have dn := nz _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at od
  have den : fo ≤ d₂+2*dz := by
    change fo=d₂+2*(B.den.natDegree:ℤ) at od
    have le : (B.den.natDegree:ℤ) ≤ dz := by unfold dz; exact_mod_cast le_max_right _ _
    omega
  have large : NativeAlphaData.bound4 D s-2097152 < 4*ρ := by
    change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152 < 4*ρ
    have an : 0 ≤ a := by unfold a; positivity
    have ln : 0 ≤ l := by unfold l; positivity
    have en : 0 ≤ ε := le_max_left _ _
    have v0 : 0 ≤ (D.n3:ℤ) := by positivity
    change 3*t+4*l<1048576+(D.n3:ℤ) at gateI
    have t0 : 0 ≤ t := by unfold t; clear * - w0; omega
    clear * - kcap Rlo' gateI an ln en v0 hCap t0
    omega
  obtain ⟨ts,ru⟩ := A.companion_T_degree39 B Rn Tn Φn norm large
  refine companion_projection6430 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
    (NativeAlphaData.bound4 D s) pole (B6407H16Total.nativeExceptional D) (by positivity) (by unfold z; positivity) (zCap.trans aCap) zCap qcap (by positivity) (by positivity)
    (by positivity) (by simp [l]) (by unfold dz; positivity) (by unfold dy; positivity)
    aCap hCap (le_max_left _ _)
    kcap phiCap fdeg poleBudget degreeBudget comp polar.1 polar.2 rfl
    (A.second_plane_degree_cap bn qn Rn p2 q2 width) Rlo' extra den ru short46 ?_
  by_cases Pzero : A.P=0
  · left
    have inf := A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
    change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
    refine ⟨A.source_balance48 B bn Pzero,(A.second_phi_cross_zero B Pzero Φn).2.2.2,by linarith only [inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
    · have f : -3*spatialDegree (nativeShiftedQuotient s q r)+18*pole+
          max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) ≤ 18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ) :=
        finite.2.2 Pzero
      linarith only [loss,f]
    · exact (total.2 Pzero).1
    · rw [loss]
      simp only [one_mul]
      obtain ⟨tag,row⟩ := (total.2 Pzero).2.2
      have aux40 := (row true).1
      have add43 := (row true).2
      have add45 := (row false).2
      have row := (row false).1
      cases tag with
      | fourth => exact Or.inl (Or.inl (Or.inl ⟨add45,row,aux40,add43⟩))
      | root41 => exact Or.inl (Or.inl (Or.inr (Or.inl ⟨row,aux40,add45,add43⟩)))
      | tilt41 =>
        left; left
        have lo : 8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
            NativeAlphaData.bound4 D s+4*ρ-4194304 := by
          unfold ρ
          clear * - ts
          omega
        refine Or.inr (Or.inr ⟨row,?_,?_,?_⟩)
        · exact aux40
        · change 0 ≤ 17*(k-4*(D.n3:ℤ))-6*(-spatialDegree (nativeShiftedQuotient s q r))+4*a-4*z+58*l+4*dy+
            8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*spatialDegree T at add43
          have lt : 4*spatialDegree T ≤ 4*ρ-2097152 := by unfold ρ; linarith only [ts]
          linarith only [add43,lo,lt]
        · change 0 ≤ 10*(k-4*(D.n3:ℤ))-3*(-spatialDegree (nativeShiftedQuotient s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
            8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*ρ at add45
          linarith only [add45,lo]
      | even =>
        left; right
        have lo : 8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
            NativeAlphaData.bound4 D s+4*ρ-4194304 := by
          unfold ρ
          clear * - ts
          omega
        change 0 ≤ 18*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+5*a+4*d₂-d₁-z+68*l-12*(D.n1:ℤ)+
          16*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at aux40
        change 0 ≤ 9*(k-4*(D.n3:ℤ))-4*pole+4*a-2*z+32*l-4*(D.n1:ℤ)+
          8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*((B6407H16Total.nativeExceptional D:ℤ)+D.n3) at row
        change 0 ≤ 21*(k-4*(D.n3:ℤ))-20*pole+6*a+4*d₂+68*l-4*(D.n1:ℤ)+
          8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add45
        exact ⟨add43,by linarith only [aux40,lo],by linarith only [row,lo],by linarith only [add45,lo]⟩
      | product =>
        right; left
        change 0 ≤ 24*(k-4*(D.n3:ℤ))-24*pole+6*a+8*d₂-z+80*l-5*(D.n1:ℤ)+
          4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at row
        have lo : 4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) ≤
            NativeAlphaData.bound4 D s+4*ρ-4194304 := by
          unfold ρ
          clear * - ts
          omega
        change 0 ≤ 12*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
          4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at aux40
        change 0 ≤ 6*(k-4*(D.n3:ℤ))+4*a+2*d₂-4*z+22*l-2*(D.n1:ℤ)+
          4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add43
        change 0 ≤ 9*(k-4*(D.n3:ℤ))-4*pole+3*a+2*d₂-z+30*l-2*(D.n1:ℤ)+
          4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add45
        exact ⟨by linarith only [row,lo],by linarith only [aux40,lo],by linarith only [add43,lo],by linarith only [add45,lo]⟩
      | quotient => exact Or.inr (Or.inr (Or.inl ⟨row,aux40⟩))
      | logarithm => exact Or.inr (Or.inr (Or.inr row))
  · right
    have degP : 2*dp+d₁+1≤ a+h := by
      have hb := A.first_cross_degree bn Pzero
      unfold a h dp d₁
      linarith only [hb]
    have cross38 := A.cross_degree_split6438 B bn Pzero
    have odd : d₂ ≤ fo := by
      change fo=d₂+2*(B.den.natDegree:ℤ) at od
      omega
    refine ⟨degP,?_,odd,?_,cross38,A.first_plane_degree_cap bn qn Pzero Rn p2 q2 width On,?_,?_⟩
    · have f : -2*spatialDegree (nativeShiftedQuotient s q r)+2*pole ≤
          4*k+dp+d₂+14*l-16*(D.n3:ℤ) := finite.1 Pzero
      linarith only [loss,f]
    · rw [loss]
      exact total.1 Pzero
    · have split := A.split_infinity_6434 B Rn Tn Φn norm large
      change fo=d₂+2*(B.den.natDegree:ℤ) at od
      rcases split with left|right
      · exact Or.inl (by linarith only [poleLower,od,left])
      · exact Or.inr (by linarith only [poleLower,right])
    · obtain ⟨route,prod39,paid,paidB⟩ := Companion35.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
        cap primitive Pzero
      rw [loss]
      refine ⟨paidB,?_⟩
      cases route with
      | product =>
        left
        simp only [Companion35.score,Companion35.Case.cap] at paid
        have md : spatialDegree Kd = spatialDegree (nativeDeterminantValue p q r) := rfl
        clear * - paid md
        omega
      | flat =>
        right; left
        exact paid
      | logarithm =>
        right; right
        simp only [Companion35.score,Companion35.Case.cap,mul_zero,add_zero] at paid
        exact paid
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
