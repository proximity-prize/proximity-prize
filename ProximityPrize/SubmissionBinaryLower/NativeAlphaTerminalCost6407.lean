import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (x : K[X]) (h : x≠0) : planeMap x≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

theorem NativeAlphaData.TerminalData.cross_order {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (x : L) :
    ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (A.terminalCross B)) := by
  have e (u : E) (hn : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr hn
  have fn := e _ B.next_ne
  have wn := e _ (nz _ data.cross_ne)
  have gn := e _ (nz _ (C_ne_zero.mpr A.gamma_ne))
  have h := congrArg (ord x ∘ ext) (A.cross_eq B)
  have o : ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))) := by
    simpa only [Function.comp_apply,map_mul,map_pow,ord_mul x fn (pow_ne_zero 2 wn),
      ord_pow x wn,Nat.cast_ofNat] using h
  unfold NativeAlphaData.terminalCross
  rw [map_mul,ord_mul x gn wn,extended_constant_order,zero_add]
  exact o

private theorem high_adjust (loss k P f₂ c x : ℤ)
    (h : loss≤ k-4*c+P+f₂+0) (px : P+f₂=2*x) :
    loss-k≤2*x-4*c := by omega

private theorem low_adjust (loss k P f₂ c x : ℤ)
    (h : loss≤ k+P+f₂+5) (px : P+f₂=2*x) (cz : c=0) :
    loss-k≤2*x+5-4*c := by omega

theorem NativeAlphaData.TerminalData.cost_bound {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    -ord x (ext (nativeShiftedQuotient s q r))-ord x (ext (nativeDeterminantValue p q r))≤
      2*ord x (ext (A.terminalD B))+5*squarePolarAllowance D x-4*alphaThreeCredit D x := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let H := ext ((D.f1.map planeMap).eval (planeValue s))
  let M := ext (planeMap Ndom)
  let a₀ := ord x a
  let o := ord x (ext A.layer.next)
  let g := ord x (ext (planeMap A.G))
  let g₁ := ord x (ext (planeMap (A.secondG B)))
  let y₁ := ord x (ext (planeMap A.Y))
  let z := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
  let θ := ord x (ext (planeMap q))
  let ρ := ord x (ext R)
  let k := ord x (ext (nativeDeterminantValue p q r))
  let loss := -ord x (ext (nativeShiftedQuotient s q r))
  let P := ord x (ext A.P)
  let xx := ord x (ext (A.terminalD B))
  let wp := ord x (ext (A.terminalCross B))
  let f₂ := ord x (ext B.next)
  let i := squarePolarAllowance D x
  let c := alphaThreeCredit D x
  let zd := ord x (ext (planeMap B.den))
  let yd := ord x (ext (planeMap A.layer.den))
  obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,polar,polarLower,payer,wL,tL,nodes⟩ :=
    native_alpha_terminal_plane_orders A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
  let h := ord x b-e
  let ep := (m+1)/2
  let pb := (max 0 (θ-ep-h-i)+1)/2
  have plt : P≥0 := A.cross_order_nonnegative bn x (by
    intro eq
    have w := A.cross_eq B
    rw [eq] at w
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.cross_ne)) w.symm)
  obtain ⟨xxEq,vEq,kEq,scEq,jEq,fwEq,fwEq',qEq,loEq,tri,wpC,fwL,line⟩ := data.order_rows qn p0 q2 r2 x
  have Pord : P=f₂+2*wp := data.cross_order x
  change xx=f₂+wp at xxEq
  have pd : P+f₂=2*xx := by linarith only [Pord,xxEq]
  change (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1) at site
  by_cases low : i=0
  · have ol' : o≥0 := by change -i≤ o at ol; rw [low] at ol; linarith only [ol]
    have bh' : h≥0 := by change -i≤ h at bh; rw [low] at bh; linarith only [bh]
    change 2*ep-2*i+4*c≤ k at kC
    rw [low,mul_zero,sub_zero] at kC
    have kl : k-4*c≥2*ep-0 := by linarith only [kC]
    change loss≤ max 0 (2*m-θ)+2*i at uC
    rw [low,mul_zero] at uC
    have polar' : ep>θ-m → θ-m-0-a₀=2*ρ := by
      change (ep>θ-m→θ-m-i-a₀=2*ρ) at polar
      rwa [low] at polar
    have pb' : pb=((max 0 (θ-ep-h-0)+1)/2) := by unfold pb; rw [low]
    have pp : P≥ g-0-ρ-pb := by
      change P≥ g-i-ρ-pb at payer
      rwa [low] at payer
    have kP := terminal_high_signed_cost o g a₀ h m (k-4*c) P loss ρ θ ep pb z f₂
      aReg ol' bh' qOrd m0 mθ rfl kl uC zB oB pb' polar' plt pp
    change loss-k≤2*xx+5*i-4*c
    rw [low,mul_zero,add_zero]
    exact high_adjust _ _ _ _ _ _ kP pd
  · have eOne : e=1 ∧ i=1 := by
      rcases site with h|h|h
      · exact (low h.2).elim
      · exact (low h.2).elim
      · exact h
    obtain ⟨e1,i1⟩ := eOne
    have hl : h≥ -1 := by change -i≤ h at bh; rwa [i1] at bh
    have c0 : c=0 := by
      unfold c alphaThreeCredit
      apply if_neg
      intro hit
      have loc := Finset.mem_map.mp hit
      obtain ⟨j,jm,jx⟩ := loc
      have jj := (Finset.mem_filter.mp jm).2
      have lh : x∈squarePolarLowNodes D := by
        by_contra no
        have eq : squarePolarAllowance D x=0 := by simp only [squarePolarAllowance,no,ite_false]
        omega
      obtain ⟨j',jl,jx'⟩ := Finset.mem_map.mp lh
      have jEq : j'=j := BinaryIRSProfile.domain.injective ((jK).injective (jx'.trans jx.symm))
      have lk := (Finset.mem_filter.mp jl).2
      subst j'
      omega
    change 2*ep-2*i+4*c≤ k at kC
    rw [i1,c0,mul_zero,add_zero] at kC
    change loss≤ max 0 (2*m-θ)+2*i at uC
    rw [i1,mul_one] at uC
    change (ep>θ-m→θ-m-i-a₀=2*ρ) at polar
    rw [i1] at polar
    have ca : ∀ hm : 0< m, a₀+0-4*m≥ min 0 (min (1+h-2*m) (a₀+3+z+4*(ρ-g₁))) := by
      intro hm
      let V := ext (planeValue s+planeMap (C y))
      let cY := ext (planeMap (D.f1.eval (C y)))
      have an : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
      have bn : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
      have Hform : H=a*V^4+b*V^2+cY := by
        have eq₀ : (D.f1.map planeMap).eval (planeValue s)=
            planeMap (D.gj 2)*(planeValue s+planeMap (C y))^4+
            planeMap (D.gj 1)*(planeValue s+planeMap (C y))^2+planeMap (D.f1.eval (C y)) :=
          native_alpha_terminal_shifted_slope_eq s y
        simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext eq₀
      obtain ⟨Vn,ordV⟩ := pos hm
      change ord x V=e-i-m at ordV
      rw [e1,i1] at ordV
      have co : cY=0 ∨ 0≤ ord x cY := by
        right
        change 0≤ ord x (ext (planeMap _))
        rw [extended_polynomial_order]
        positivity
      obtain ⟨hn,ho⟩ := data.slope_order x
      change H≠0 at hn
      change ord x H=a₀+3*ord x M+z+4*(ρ-g₁) at ho
      change ord x M=e at me
      rw [me,e1,mul_one] at ho
      have eqb : ord x b=1+h := by unfold h; rw [e1]; ring
      have lb := terminal_quartic_first_bound x an bn Vn hn Hform 0 co
      rw [ordV,eqb,ho] at lb
      have va : ord x a+4*(1-1-m)=a₀+0-4*m := by dsimp only [a₀]; ring
      have vb : 1+h+2*(1-1-m)=1+h-2*m := by ring
      rwa [va,vb] at lb
    have zd0 : 0≤ zd := by dsimp only [zd]; rw [extended_polynomial_order]; positivity
    have yd0 : 0≤ yd := by dsimp only [yd]; rw [extended_polynomial_order]; positivity
    have kP := terminal_low_signed_cost o g a₀ h y₁ m k P loss ρ θ ep g₁ z f₂ wp zd yd
      aReg hl factor qOrd m0 mθ rfl kC uC yB zB zd0 oB polar Pord plt yd0 wpC.1 ca
    change loss-k≤2*xx+5*i-4*c
    rw [i1,mul_one]
    exact low_adjust _ _ _ _ _ _ kP pd c0


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
