import ProximityPrize.SubmissionLower.Jet91Caps
import ProximityPrize.SubmissionLower.Jet91PolarBase
import ProximityPrize.SubmissionLower.Port79_41

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Tight
noncomputable section
open K1_13 (Shape)
open Koala6978.Jet4.Subcase2bCore
open Contact83Low48Price (BentCap)
open Part41 (bank)
open Jet91 (priceZ caps delta)
private def q0 (a:Shape) (b j t u:ℕ) : ℕ :=
  a.b * (1959542014704537600 +
      148199098329446400*j*j +
      1078565601829017600*j +
      1432591283851315200*t*t +
      3342729071849932800*t +
      955060855900876800*j*t) +
  a.j * (5716008201969100800 +
      848030837730969600*b +
      74099549164723200*j*j +
      2192125417640524800*j +
      222298231731148800*b*j +
      3548545076666188800*t*t +
      9820278300689740800*t +
      716294302244812800*b*t +
      2321785873827993600*j*t +
      230534764098048000*u +
      74099964927744000*j*u +
      238766553656064000*t*u) +
  a.t * (2980429069187635200 +
      82332432041472000*b +
      971527422381926400*j*j +
      3350934314131046400*j +
      49399607051366400*b*j +
      214064532725760000*t +
      131732531848396800*j*t +
      24699834321408000*u +
      16466658872832000*j*u)

private def q1 (a:Shape) (b j t u:ℕ) : ℕ :=
  a.b * (7912229249675059200 +
      185249219378227200*j*j +
      2457643893790464000*j +
      1790742453989529600*t*t +
      7521130810493798400*t +
      1193828302659686400*j*t) +
  a.j * (22691033537129164800 +
      1794859226501529600*b +
      92624609689113600*j*j +
      5390762539441536000*j +
      259348352779929600*b*j +
      4435689641778662400*t*t +
      20799394678004659200*t +
      835678025624217600*b*t +
      2902237770258892800*j*t +
      662784667288934400*u +
      111150085976524800*j*u +
      358150277035468800*t*u) +
  a.t * (4845287995310131200 +
      107032512740659200*b +
      1214411549257267200*j*j +
      4775306188802457600*j +
      57632967284428800*b*j +
      296398258244812800*t +
      164665972780646400*j*t +
      41166616381747200*u +
      24700019105894400*j*u)

def fastPrice (g a:Shape):ℕ :=
  let b:=g.b-g.j
  let j:=g.j-(3*g.t+3)
  let u:=max g.b (g.j+1)-(g.j+1)
  if g.t < 2 then q0 a b j (g.t-1) u else q1 a b j (g.t-2) u

private theorem low_eq (g a:Shape) (ht:g.t=1) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    ambientMixZ (a,0) (bank,0) (bentGraph77 g) (bentLift77 (K1_13.taylorLength-4) g)
      (bentLift77 (K1_13.taylorLength-3) g) = (fastPrice g a:ℤ) := by
  rw [ambientMixZ_eq_chamberMixZ]
  have hw : g.j+1 ≤ max g.b (g.j+1) := le_max_right _ _
  norm_num [fastPrice,q0,bank,bentGraph77,bentLift77,Contact83Low48BentSupport.graph,
    Contact83Low48BentSupport.lifted, K1_13.taylorLength, ht]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    Nat.cast_sub hb,Nat.cast_sub hw,Nat.cast_sub (show 1≤g.b by omega),
    Nat.cast_sub (show 2≤g.j by omega),Nat.cast_sub (show 6≤g.j by omega)]
  simp only [chamberMixZ,s3]
  ring

private theorem high_eq (g a:Shape) (ht:2≤g.t) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    priceZ (delta g) (caps g a bank) = (fastPrice g a:ℤ) := by
  let c:=caps g a bank
  change ambientMixZ (a,0) (bank,0) (Jet91.cap (c 2)) (Jet91.cap (c 3)) (Jet91.cap (c 4))
    - 2 * ((c 3).v:ℤ) * (c 4).v *
      ambientMixZ (a,0) (bank,0) (⟨0,0,0⟩,1) (delta g,0) (Jet91.graphDown (c 2),0) = _
  rw [ambientMixZ_eq_chamberMixZ,ambientMixZ_eq_chamberMixZ]
  have hw : g.j+1 ≤ max g.b (g.j+1) := le_max_right _ _
  have hn : ¬g.t<2 := by omega
  norm_num [c,caps,Jet91.cap,Jet91.graphDown,Jet91.gamma,Jet91.lam,Jet91.Wide.H,delta,
    fastPrice,hn,q1,bank,Contact83Low48BentSupport.graph,Contact83Low48BentSupport.lifted,
    K1_13.taylorLength]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    Nat.cast_sub hb,Nat.cast_sub hw,Nat.cast_sub hj,Nat.cast_sub ht,
    Nat.cast_sub (show 1≤g.b by omega),Nat.cast_sub (show 2≤g.j by omega),
    Nat.cast_sub (show 6≤g.j by omega),Nat.cast_sub (show 2≤g.b by omega),
    Nat.cast_sub (show 1≤max g.b (g.j+1) by omega),
    Nat.cast_sub (show 3≤g.j by omega),Nat.cast_sub (show 1≤g.t by omega)]
  simp only [chamberMixZ,s3]
  ring

theorem fastPrice_raw (g a:Shape) (ht:1≤g.t) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    fastPrice g a = (if g.t < 2 then
      ambientMixZ (a,0) (bank,0) (bentGraph77 g) (bentLift77 (K1_13.taylorLength-4) g)
        (bentLift77 (K1_13.taylorLength-3) g)
      else priceZ (delta g) (caps g a bank)).toNat := by
  split
  · rw [low_eq g a (by omega) hb hj,Int.toNat_natCast]
  · rw [high_eq g a (by omega) hb hj,Int.toNat_natCast]

#print axioms fastPrice_raw

def signed (g a : Shape) : ℤ :=
  if g.t < 2 then
    ambientMixZ (a,0) (bank,0) (bentGraph77 g) (bentLift77 (K1_13.taylorLength-4) g)
      (bentLift77 (K1_13.taylorLength-3) g)
  else priceZ (delta g) (caps g a bank)

theorem fastPrice_eq (g a:Shape) (ht:1≤g.t) (hb:g.j≤g.b) (hj:3*g.t+3≤g.j) :
    fastPrice g a = (signed g a).toNat := fastPrice_raw g a ht hb hj

#print axioms fastPrice_eq






end
end Koala6979.Solve12.Tight
