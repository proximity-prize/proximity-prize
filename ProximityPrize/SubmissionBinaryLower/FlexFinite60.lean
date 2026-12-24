import ProximityPrize.SubmissionBinaryLower.FlexOutside60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
include NL in
theorem finiteOne60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (c:ℝ) (hc:c=0∨c=1∧(μ (D.gj 2)).eval x=0∧∃j:I,point j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0):
  t.excess60 (some x)+c≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   (40*(ordK(x,U):ℝ)+58*ordK(x,T)+23*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases hx':∃j:I,point j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0
  ·obtain ⟨j,rfl,hj,cl⟩:=hx'
   have hj':point j∈lowSet D:=Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
   rw[if_pos hj']
   obtain ⟨d,div,fee⟩:=t.lowSingle60 NL j hj cl
   have cle:c≤(if (μ (D.gj 2)).eval (point j)=0 then (1:ℝ) else 0):=by
    rcases hc with rfl|⟨rfl,zero,_⟩
    ·split<;>norm_num
    rw[if_pos zero]
   have b:=m.finite t.ct tp aux (point j) hx div
   refine (le_trans (add_le_add le_rfl cle) fee).trans ?_
   have b':3*(d:ℝ)≤3*ordK(point j,U)+3*ordK(point j,T)+ordK(point j,m.q):=by exact_mod_cast b
   have h1:0≤(ordK(point j,r):ℝ):=by positivity
   have h2:0≤(ordK(point j,T):ℝ):=by positivity
   have h3:0≤(ordK(point j,U):ℝ):=by positivity
   have h4:0≤(ordK(point j,m.q):ℝ):=by positivity
   by_cases md:d=0∧markFour51 D j
   case neg=>
    rw[if_neg md]
    unfold unit60
    split_ifs<;>linarith only[b',h1,h2,h3,h4]
   rw[if_pos md]
   obtain ⟨rfl,mt⟩:=md
   rw[Nat.cast_zero,mul_zero,add_zero]
   split
   ·rename_i deep
    have p:=m.lowMarkerPay60 rn j hx cl mt
    rw[if_pos deep] at p
    have p':(4:ℝ)≤4*ordK(point j,r)+ordK(point j,m.q):=by exact_mod_cast p
    unfold unit60
    split_ifs<;>linarith only[p',h1,h2,h3,h4]
   ·rename_i deep
    have p:=m.lowMarkerPay60 rn j hx cl mt
    rw[if_neg deep] at p
    have pn:1≤ordK(point j,r)+ordK(point j,m.q):=by omega
    have p':(1:ℝ)≤ordK(point j,r)+ordK(point j,m.q):=by exact_mod_cast pn
    unfold unit60
    split_ifs<;>linarith only[p',h1,h2,h3,h4]
  have cz:c=0:=hc.resolve_right (fun k=>hx' k.2.2)
  rw[cz,add_zero]
  have zero:∀y,some x=some y→marksLow D T y=0:=by
   intro y eq
   obtain rfl:=Option.some.inj eq
   by_cases ongrid:∃j:I,point j=x
   case neg=>exact off_marksLow D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[marksLow_eq,badgeLow,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,marks_eq,badge,if_pos k]
   exact hx' ⟨j,rfl,ll⟩
  obtain ⟨d,div,pay⟩:=t.unsite60 NL (some x) hx zero
  have b:=m.finite t.ct tp aux x hx div
  have dc:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
   unfold lowBase60;split_ifs<;>norm_num
  refine pay.trans (le_trans ?_ (le_add_of_nonneg_left dc))
  change (if t.tier.e=13 then 33 else if t.tier.e=14 then 182/5 else 40)*(d:ℝ)+18*ordK(x,T)≤_
  have b':3*(d:ℝ)≤3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast b
  unfold unit60
  split_ifs<;>linarith only[b',Nat.cast_nonneg (α:=ℝ) (ordK(x,U)),
    Nat.cast_nonneg (α:=ℝ) (ordK(x,r)),Nat.cast_nonneg (α:=ℝ) (ordK(x,T))]
theorem unmarkedSplit60 :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.excess60 x)=
  t.excess60 none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.excess60 (some x):=by
  rw[Finset.sum_filter,places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]
