import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430

-- Source unit FourthMoveApply47.lean
section UnitOfFourthMoveApply47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



structure MoveRaw47 (d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) : Prop where
  low : kind.lowAllowance=0
  three : kind.threeCredit=0
  middle : n.middle=n.leading+2*d
  det : n.determinant=2*n.leading+4*d
  wr : n.wronskianOrder=n.leading+d
  cross : 2*n.crossOrder=n.leading+d
  noG : n.secondNumerator=0

theorem MoveRaw47.paid {d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (raw:MoveRaw47 d kind n) (pr:TerminalPointRows kind n) :
    n.determinantRoot-2*d=n.leading ∧
    2*n.terminalDenominator+n.finalSource-d=n.leading ∧
    n.secondNumerator-n.firstDirection+d=0 ∧ n.finalSource=0 := by
  obtain ⟨_,_,a,b,c,e,f⟩:=raw
  have a1:=pr.first_factor
  have a2:=pr.first_source_simple
  have a3:=pr.second_factor
  have a4:=pr.second_source_simple
  have a5:=pr.wronskian
  have a6:=pr.cross_formula
  have a7:=pr.w_eq
  have a8:=pr.phi_eq
  have a9:=pr.det_eq
  have a10:=pr.polar_eq
  have a11:=pr.polar_triangle
  have a12:=pr.root_triangle
  have a13:=pr.shift_triangle
  have a14:=pr.D_eq
  omega

theorem Point39.move47 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (db:ℤ) (raw:MoveRaw47 db kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (V : ℤ)
    (S : ℤ) (P : Weight) (pzero : P.V=0) (val : Valid45 t gSpec45 P) (plus:0≤ P.A ∧ 0≤ P.B)
    (range : Range43 t ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t= -512 → n.secondDenominator=0) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score (K-2*db) (r-db) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear

  obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K-2*db=_ at dK
  change r-db=_ at dr
  change w+db=_ at dw
  change e=0 at de
  have d0 : δ=0 := raw.low
  have v0 : v=0 := raw.three
  have g0 : G=0 := raw.noG
  have i0 : bc=0 := by change bc≤δ at bci;omega
  have h0 := hh0 g0
  rw [g0] at fresh hc
  rw [dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16≤ H at hH
  change 16∣H at h16
  have c0 : c=0 := by simpa using hc
  have hX : -2*H≤ H*h := by nlinarith only [hH,hh]
  have q : Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h) :=
    ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  have zz:=zero45 (0-0+0) hH hzd hzdiv
    (by linarith only [hb,dK,dr,dw]) hL0 h0 fresh
  have v := val.zero (b:=0) q range (by decide) (by decide) (by decide)
    (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
    (by decide) (by decide) zz
  have x:=pr.leading_nonneg
  have y:=mul_nonneg plus.1 x
  have z:=mul_nonneg plus.2 x
  simp only [Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add] at v ⊢
  linarith only [v,y,z]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthMoveApply47

-- Source unit FourthMoveSupport47.lean
section UnitOfFourthMoveSupport47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



def MovePrice47 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) : Prop := ∀
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (V : ℤ)
    (S : ℤ) (P : Weight) (pzero : P.V=0) (val : Valid45 t gSpec45 P) (plus:0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B)
    (range : Range43 t ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance) (bcz:kind=.zero → bc=0)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t= -512 → n.secondDenominator=0),
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score (K-2*(db+dt)) (r-db-2*dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)

theorem MoveRaw47.price {db:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (raw:MoveRaw47 db kind n) (pr:TerminalPointRows kind n) : MovePrice47 db 0 kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  simpa only [add_zero,mul_zero,sub_zero] using
    Point39.move47 pr db raw j hj b Λ h c t bc V S P pzero val ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp

theorem MovePrice47.free {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (pr:TerminalPointRows kind n) : MovePrice47 0 0 kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  simpa only [mul_zero,sub_zero,add_zero] using
    Point39.apply45 pr j hj b Λ h c t bc V S P pzero val range bc0 bci so hsp

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


def MoveSupport47 (data:A.TerminalData B r) (cut pole:K[X]) : Prop :=
  ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind), TerminalSiteAt D x kind →
    TerminalPointRows kind (data.pointNumbers x m) →
    MovePrice47 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m)

theorem zero_site47 {x:L} (site:TerminalSiteAt D x .zero) : orderOneCredit D x=0 := by
  cases site with
  | zero i hx hi =>
    rw [orderOneCredit,ite_eq_right]
    intro h
    obtain ⟨j,hj,h⟩:=Finset.mem_map.mp h
    have e : j=i := BinaryIRSProfile.domain.injective
      ((jK).injective (h.trans hx))
    subst j
    have hj:=(Finset.mem_filter.mp hj).2
    omega
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthMoveSupport47

-- Source unit FourthTShape47.lean
section UnitOfFourthTShape47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary




structure TShape47 (i a h u y g G e p m K w r : ℤ) : Prop where
  low : i=0 ∨ i=1
  lead : 0≤ a
  mid : -i≤ h
  first : -i≤ u
  org : y=0 ∨ y=1
  src : e=0 ∨ e=1
  num : 0≤ g
  poly : 0≤ p
  nonneg : 0≤ m
  factor : a+h=2*u+y
  pay : r=u+2*p
  parity : (r-e)%2=0
  wr : m≤2*(u+2*g)
  det : m≤2*K+2*i
  shift : 2*w-r≤ max 0 (2*m-(u+2*g))+2*i
  midpay : g-i-G+w-(max 0 (u+2*g-(m+1)/2-h-i)+1)/2≤(u-e)/2+2*p
  origin : i=1 → y=(if 0< g then 1 else 0)
  zero : G=0 → i=1 → e=0
  pos : 0< G → i=1 → e=1
  cross : 0< G → (p< G → g=p) ∧ (G≤ p → G≤ g)
  triP : min K (u+g+p-w)≤ a+2*G-2*w
  triK : min (a+2*G-2*w) (u+g+p-w)≤ K
  triS : min K (a+2*G-2*w)≤ u+g+p-w

namespace TShape47

variable {i a h u y g G e p m K w r : ℤ} (s:TShape47 i a h u y g G e p m K w r)

include s

theorem basic (gn : 0≤ G) : 0≤ r ∧ -i≤ K ∧ 2*w-r-6*i≤4*K := by
  have i0:=s.low
  have m0:=s.nonneg
  have d:=s.det
  have b:=s.shift
  have v:=s.wr
  have ur:=s.pay
  have n:=s.num
  have first:=s.first
  have p0:=s.poly
  have e0:=s.src
  have par:=s.parity
  have ge : 0≤ r := by
    rcases eq_or_lt_of_le gn with z|l
    · have h:=s.zero z.symm
      omega
    by_cases h : p< G
    · have :=(s.cross l).1 h
      omega
    omega
  omega

theorem atZero (z:G=0) :
    w≤ r+i ∧ (e=1 → w< r) ∧ (w<0 → -w≤ K) := by
  have h0 := s.basic z.ge
  have a0 := s.lead
  have b0 := s.mid
  have u0 := s.first
  have p0 := s.poly
  have g0 := s.num
  have i0 := s.low
  have y0 := s.org
  have e0 := s.src
  have o := s.origin
  have d := s.zero z
  have m0 := s.nonneg
  have fa := s.factor
  have ur := s.pay
  have pe := s.parity
  have mp := s.midpay
  have t := s.triP
  have k := s.triK
  have sh := s.shift
  have wr := s.wr
  have nn : 0≤ u := by omega
  refine ⟨?_,?_,?_⟩
  · split_ifs at o <;> omega
  · intro he
    omega
  · omega

theorem atFar (pos : 0< G) (pg:G≤ p) : 2*G-i≤ r ∧ w≤ r := by
  have h0:=s.basic pos.le
  have gg:=(s.cross pos).2 pg
  have i0:=s.low
  have fa:=s.factor
  have mi:=s.mid
  have fs:=s.first
  have yo:=s.org
  have ur:=s.pay
  have t:=s.triP
  omega

theorem atNear (pos : 0< G) (pg:p< G) (kw:K=r-w) : 3*w≤2*r+3*i := by
  have gg:=(s.cross pos).1 pg
  have ur:=s.pay
  have sh:=s.shift
  have det:=s.det
  have nn:=s.nonneg
  have i0:=s.low
  omega

theorem atMain (pos : 16≤ G) (pg:p< G) (lf:a+2*G-w-r≤0) (rw:r< w) :
    w=2*G+a-r ∧ w≤2*r+i ∧ 5*w≤4*G+4*r-2*e+5*i+2 := by
  have gg:=(s.cross (by omega)).1 pg
  have ur:=s.pay
  have sh:=s.shift
  have wr:=s.wr
  have tp:=s.triP
  have ts:=s.triS
  have a0:=s.lead
  have i0:=s.low
  have br:=s.basic (by omega)
  have he:=s.mid
  have mp:=s.midpay
  have par:=s.parity
  have eq : w=2*G+a-r := by omega
  have mw : w-i≤ m := by omega
  refine ⟨eq,by omega,?_⟩
  have mp4 : 4*((max 0 (u+2*g-(m+1)/2-h-i)+1)/2)≤2*r-m+2 := by omega
  omega

end TShape47

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTShape47

-- Source unit FourthTPoint47.lean
section UnitOfFourthTPoint47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary




theorem t_s47 (d L i B a b u y wr m K w e : ℤ)
    (l0:0 ≤ L) (l1:L ≤ 1) (i0:0 ≤ i) (i1:i ≤ 1) (bc:0 ≤ B) (bi:B ≤ i)
    (al:4*d+L ≤ a) (bl:2*d+L ≤ b+i)
    (ff:a+b=2*u+y) (ya:y ≤ 1) (wy:u ≤ wr) (wl:i=1 → y=1 → u+2 ≤ wr)
    (pe:(u-3*d+L-e)%2=0) (e0:0 ≤ e) (e1:e ≤ 1)
    (k0:2*d+L ≤ K+i)
    (km:m+3*d+L+B ≤ 2*K+2*i)
    (ka:min (a-1+max L B) (wr+(b+i+max L B)/2) ≤ 2*K+2*i)
    (qw:4*w ≤ e+max (a+3*i-max L B) (max (4*m+3*i) (2*m+a+2*i-b))) :
    B-3*i ≤ 2*(K-2*d)-(w-d+L) := by
  have wu : a+b+i ≤ 2*wr+1 := by omega
  have ak : a-4*d+2*L ≤ 4*(K-2*d)+4*i+1 := by
    clear * - al bl k0 ka wu l0 bc i1
    omega
  have ex : B=1 → K-2*d= -1 → a-4*d+e ≤ 1 := by
    intro b1 k
    have := min_le_iff.mp ka
    have wr0 : 3*d-1 ≤ u := by omega
    have wr1 : a>4*d → wr ≤ 3*d := by omega
    by_cases gt : a>4*d
    · have uu : u=3*d := by omega
      omega
    omega
  rcases le_total (max (4*m+3*i) (2*m+a+2*i-b)) (a+3*i-max L B) with h|h
  · rw [max_eq_left h] at qw
    clear * - qw ak k0 i1 i0 bc bi e1 l0 l1 ex
    omega
  rw [max_eq_right h] at qw
  clear * - qw ak k0 km bl i1 i0 bc bi e1 l0 l1
  omega

structure TPoint47 (d : ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) (B m : ℤ) : Prop where
  low : kind.isNode=kind.lowAllowance
  three : kind.threeCredit=0
  b0 : 0 ≤ B
  bi : B ≤ kind.lowAllowance
  one : kind=.one → B=1
  pos : 1 ≤ d
  a : 4*d+d%2 ≤ n.leading
  b : 2*d+d%2 ≤ n.middle+kind.lowAllowance
  m0 : 0 ≤ m
  wr : 3*d+d%2 ≤ n.wronskianOrder
  wrm : m+5*d+2*(d%2) ≤ 2*n.wronskianOrder
  det : 2*d+d%2 ≤ n.determinantRoot+kind.lowAllowance
  detm : m+3*d+d%2+B ≤ 2*n.determinantRoot+2*kind.lowAllowance
  deta : min (n.leading-1+max (d%2) B) (n.wronskianOrder+(n.middle+kind.lowAllowance+max (d%2) B)/2) ≤ 
    2*n.determinantRoot+2*kind.lowAllowance
  slope : 4*(n.secondNumerator-n.firstDirection) ≤ n.finalSource+
    max (n.leading+3*kind.lowAllowance-max (d%2) B)
      (max (4*m+3*kind.lowAllowance) (2*m+n.leading+2*kind.lowAllowance-n.middle))
  shift : n.shiftedLoss ≤ max (-d-d%2) (2*m-n.wronskianOrder)+2*kind.lowAllowance
  middle : n.firstNumerator-kind.lowAllowance-n.firstDirection+
    min ((d+1)/2) ((n.middle+kind.lowAllowance+max (2*d) ((m+3*d+2*(d%2)+1)/2)-n.wronskianOrder)/2)
       ≤ n.crossOrder

namespace TPoint47

variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
    (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n)

include raw pr

theorem so (bc:ℤ) (bci:bc ≤ kind.lowAllowance) (bcz:kind=.zero → bc=0) :
    4*kind.threeCredit-3*kind.lowAllowance+bc ≤ 
    2*(n.determinantRoot-2*d)-(n.secondNumerator-n.firstDirection-d+d%2) := by
  have bi:=raw.bi
  have b0:=raw.b0
  have bo:=raw.one
  have le : bc ≤ B := by
    clear * - bi b0 bo bci bcz
    cases kind <;> simp [TerminalSiteKind.lowAllowance] at * <;> omega
  have i0 : 0 ≤ kind.lowAllowance := by cases kind <;> decide
  have i1 : kind.lowAllowance ≤ 1 := by cases kind <;> decide
  have org := pr.originY
  have low := raw.low
  have wf := pr.wronskian
  have oo := pr.first_numerator_nonneg
  have sf := pr.second_factor
  have y:=pr.first_source_simple
  have e:=pr.second_source_simple
  have s := t_s47 d (d%2) _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
    i0 i1 b0 bi raw.a raw.b pr.first_factor (by omega) (by omega) (by
      intro one hy
      have z:=org (by omega)
      split_ifs at z <;> omega) (by omega) (by omega) (by omega) raw.det raw.detm raw.deta raw.slope
  rw [raw.three]
  omega

end TPoint47

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTPoint47

-- Source unit FourthTNormalize47.lean
section UnitOfFourthTNormalize47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary




namespace TPoint47

variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
    (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n)

include raw pr

theorem normalize :
    TShape47 kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
      (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
      n.crossPolynomial (max 0 (m-d+d%2)) (n.determinantRoot-2*d)
      (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) := by
  obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
  have pe:=pr.second_factor
  have org:=pr.first_source_simple
  have ff:=pr.first_factor
  have a:=raw.a
  have b:=raw.b
  have low:=raw.low
  have v:=raw.three
  have ow:=pr.wronskian
  refine ⟨hi,by omega,by omega,by omega,org,pr.second_source_simple,pr.first_numerator_nonneg,
    pr.cross_polynomial_nonneg,le_max_left _ _,by omega,by omega,by omega,?_,?_,?_,?_,
    fun i=>pr.originY (low.trans i),?_,src,?_,?_,?_,?_⟩
  · have x:=raw.wr
    have y:=raw.wrm
    omega
  · have x:=raw.det
    have y:=raw.detm
    have z:=raw.b0
    omega
  · have x:=raw.shift
    have y:=pr.loss
    have z:=pr.phi_eq
    omega
  · have x:=raw.middle
    have y:=pr.cross_formula
    clear * - x y ow pe
    omega
  · intro z i
    have o:=pr.originY1 (low.trans i)
    simp [z] at o
    exact o
  · intro pos
    exact ⟨fun h=>(wall1_caseB_lt pr pos h).1,fun h=>(wall1_caseB_ge pr pos h).1⟩
  all_goals
    have x:=pr.w_eq
    have y:=pr.phi_eq
    have z:=pr.polar_eq
    first
    | have t:=pr.polar_triangle; clear * - x y z t; omega
    | have t:=pr.root_triangle; clear * - x y z t; omega
    | have t:=pr.shift_triangle; clear * - x y z t; omega

end TPoint47

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTNormalize47
