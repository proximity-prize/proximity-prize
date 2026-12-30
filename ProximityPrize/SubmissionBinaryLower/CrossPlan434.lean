import ProximityPrize.SubmissionBinaryLower.CrossPlan433
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg : UgZCore.Cfg :=
  ⟨4400,2800,1226,1076,2,12959,24159,26146377335,234126156,766524061,766641661,5936200000000000000,true,149354086469,3,⟨true,754,9296441800,180,168,427917,7742217356,17036562004,0,0⟩,⟨true,754,9296441800,180,168,427917,7742217356,30203113776,0,0⟩,36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200,36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800,40634508400,161615010952100,40623545400,161554554554100,40602828400,161446178631100,40675971203,161831988103702,40623545400,161554554554100,70253704151,335044427619550,70178723700,334567721930700,66177821426,309154217528200,66079035799,308537656081452⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA4k, uA4j, uA4i, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16524493425 2800 16519250550 2799 18136824703 (-2452) (-300) (-2448) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7921828641670268957446) 27801788675879160 63511337974398518 31751396948506518 (-31274267230110364) 4183575230550 (-3004719863133800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7922525248714265933976) 27801787333877246 63511690806837190 31751751314003190 (-31272910115842290) 4535237449206 (-3004855161263200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7923042917947461710176) 27801652035747846 63512046444917190 31752106952083190 (-31272866603842290) 4890295369206 (-3004584419964400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-15843657273006154148966) 55603577315487998 127022675865940234 63502793855590234 (-62548534419420292) 8367150455692 (-6009439722347600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-15845050487094148102026) 55603574631484170 127023381530817578 63503502586583578 (-62545820190884144) 9070474893004 (-6009710318606400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-15846085825560539654426) 55603304035225370 127024092806977578 63504213862743578 (-62545733166884144) 9780590733004 (-6009168836008800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:284993*1000000≤1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau+117*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
