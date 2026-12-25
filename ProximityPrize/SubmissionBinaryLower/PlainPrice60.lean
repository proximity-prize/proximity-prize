import ProximityPrize.SubmissionBinaryLower.PlainStep60
import ProximityPrize.SubmissionBinaryLower.ScalarCash65
import ProximityPrize.SubmissionBinaryLower.BlendCuts60
import ProximityPrize.SubmissionBinaryLower.FlexCuts60
set_option linter.all false



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {ℓ:ℕ} {s:KerD45Syzygy D}
theorem nodes60 (D:KerD45Data):∀i:I,D.k i=1→(1:K[X]).eval (BinaryIRSProfile.domain i)=0→
    Nonempty (Node50 D 1 (X-C (BinaryIRSProfile.domain i))):=by simp
theorem price60 (ct:ChartNative47 D) (input:AbInput47 s) (le:ℓ≤D.n0)
 (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300) {loss:ℕ} (small:loss≤gapLoss63 D)
 (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (bad66:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤342728128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):
 Ready44 s 1 1 1 0 0 ℓ∧(Criteria60 (cost D) (312821+2*D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0) ∧
 Gate60 (cost D) D.n0 D.n1 D.n3 0 0 0 0 0
  (denominator (D.gj 2)).natDegree (tags47 D).card loss 0 0:=by
 have mu63:=input.mu63
 have high:=input.high49
 obtain ⟨f,fc,_,_,_,_,tail⟩:=input
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 have width:=nodeLimit51 (r:=1) (U:=1) f fc tp jet ct (nodes60 D)
   one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have wide:10*(D.n3:ℤ)+(off s).card≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have cap:11*(D.n3:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have lo:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at lo ⊢;omega
 have dg:((denominator (D.gj 2)).natDegree:ℤ)≤cost D:=by
  have e:=LinearJet.Pencil.move_core47 (D:=D) (T₀:=1) (by simp)
  have:= (degABC D).1
  omega
 obtain ⟨sh,tail⟩:=tail
 rw[←nc] at tail
 have bad:4300000000000+1600000000*δ≤342728128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad66
  split_ifs at bad66 <;> omega
 have base:4300000000000≤342728128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad pos
  omega
 have cash:=unitCash65 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (off s).card (by clear * - mu63; omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast le) cap wide (by exact_mod_cast half) (by exact_mod_cast quarter) (Int.natCast_nonneg _) (by clear * - tail; omega) dg base
 have blend:=scalarBlend60 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss (off s).card
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (gapLoss63_le D))) cap wide (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - tail; omega) dg δ pos gl bad
 have splitLoss:loss=0∨4*loss+cost D≤312821+2*D.n3:=by
  have h:=gapLoss63_or D
  unfold cost
  rw[show wY=1048575 from rfl] at h ⊢
  clear * - h small
  omega
 have gate:=scalarCuts60 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss δ
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (gapLoss63_le D))) cap (by clear * - tail; omega) dg (by clear * - sh; omega) (by exact_mod_cast splitLoss) pos gl bad66
 obtain ⟨tlo,thi,res,lim,time⟩:=cash
 refine ⟨⟨le,le_rfl,?_,?_,?_,?_⟩,?_,?_⟩
 ·rw[natDegree_one]
  exact ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by decide,by decide,by decide,by decide,by clear * - tlo;omega⟩
 ·rw[unitGcd60,natDegree_one,unitLoss60];exact_mod_cast res
 ·rw[natDegree_one,unitLoss60];exact_mod_cast lim
 ·rw[natDegree_one,unitLoss60];exact_mod_cast time
 ·obtain ⟨j,price⟩:=rates60 (cost D) (312821+2*(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0 (by simpa only [mul_zero,add_zero] using blend)
  exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast,Nat.cast_zero,Int.cast_zero,Int.cast_add,Nat.cast_add,Int.cast_mul,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using price⟩
 unfold Gate60
 simp only[mul_zero,add_zero]
 exact_mod_cast gate
