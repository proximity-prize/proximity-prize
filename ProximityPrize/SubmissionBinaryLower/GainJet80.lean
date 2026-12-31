import ProximityPrize.SubmissionBinaryLower.TariffJet80
set_option Elab.async false
set_option linter.all false
section UnitGainShape68
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace Beam80
section
def uky(q H e β:ℕ):ℤ:=
 (219662550+7290000*(β:ℤ))*e*(430000000*q+2700*H+1)
def ula(q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(0*dt+6665136*M)*(430000000*q+2700*H+1)
def uhF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+13500*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
  + 2*ula q H M dt β-uky q H e β
def flat80(o:ℕ):ℕ:=
 (703262048713937476+2*o*(2*o+1)*43000000000)/110460000+1
def rate80(o:ℕ):ℕ:=
 (62750296429500000+2*o*(2*o+1)*430140000)/110460000+1
def ugR(t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 32092948177890+121385446*n₃+flat80 o+rate80 o*d <
 100000000*t+140283578*n₀+122905371*n₁+470656191*L+313944603*M+257564763*dt+283527684*e+84346*B
theorem u7U(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q)(hl:5*q<=H)(hi:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  unfold uhF ueB ula uky uhE uc6 slot
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ)-5*q:=by omega
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
private lemma gs68_graph_le(q o d n₀:ℕ):
  graphBill q o d n₀<=(q:ℤ)*(110460000*((flat80 o:ℤ)+rate80 o*d)):=by
 unfold graphBill
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
 have c:703262048713937476+2*(o:ℤ)*(2*o+1)*43000000000<=110460000*flat80 o:=by
  exact_mod_cast (show 703262048713937476+2*o*(2*o+1)*43000000000<=110460000*flat80 o by unfold flat80;omega)
 have m:62750296429500000+2*(o:ℤ)*(2*o+1)*430140000<=110460000*rate80 o:=by
  exact_mod_cast (show 62750296429500000+2*o*(2*o+1)*430140000<=110460000*rate80 o by unfold rate80;omega)
 linarith only[c,mul_le_mul_of_nonneg_right m (Int.natCast_nonneg d)]
theorem u7B
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β=0)(pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+464*(nᵣ:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 have hn3:(n₃:ℤ)<=2097152:=by omega
 have hgb:=gs68_graph_le 1 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at hgb
 subst β;
  (norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,nr] at pass ⊢
   have hp:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr pass)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp
   have hft:=(Int.natCast_nonneg (flat80 o))
   have hrt:=mul_nonneg (Int.natCast_nonneg (rate80 o)) (Int.natCast_nonneg d)
   linarith)
theorem u7A
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β=0)(pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+464*(nᵣ:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 have hn3:(n₃:ℤ)<=2097152:=by omega
 have hgb:=gs68_graph_le 1 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at hgb
 subst β;
  (norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,nr] at pass ⊢
   have hp:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr pass)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp
   have hft:=(Int.natCast_nonneg (flat80 o))
   have hrt:=mul_nonneg (Int.natCast_nonneg (rate80 o)) (Int.natCast_nonneg d)
   linarith)
end
section
theorem u7D
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β=0)(pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+464*(nᵣ:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 have hn3:(n₃:ℤ)<=2097152:=by omega
 have hgb:=gs68_graph_le 2 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at hgb
 subst β;
  (norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,nr] at pass ⊢
   have hp:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr pass)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp
   have hft:=(Int.natCast_nonneg (flat80 o))
   have hrt:=mul_nonneg (Int.natCast_nonneg (rate80 o)) (Int.natCast_nonneg d)
   linarith)
theorem u7C
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β=0)(pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+464*(nᵣ:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 have hn3:(n₃:ℤ)<=2097152:=by omega
 have hgb:=gs68_graph_le 2 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at hgb
 subst β;
  (norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,nr] at pass ⊢
   have hp:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr pass)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp
   have hft:=(Int.natCast_nonneg (flat80 o))
   have hrt:=mul_nonneg (Int.natCast_nonneg (rate80 o)) (Int.natCast_nonneg d)
   linarith)
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
def Allowance(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)(β:ℕ):Prop:=
 (Fintype.card (p.Charge 2700 10870 (430000000*q+2700*mixed q f.F) 6390 10300):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β <=
  slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B(hq:q=1\/q=2)(wfLo:5242874<=f.WF)(U:Finset I)(L dt B o d e β:ℕ)(bl:β=0)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)
  (nₑ:ℕ)(part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< uhF q ((ufJ f U L+10800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+10800*dt+B:ℕ):ℤ)=7200*A48-1+464*((regular f).card:ℤ)+5580*L+
   1400*(count f.k 3:ℤ)+13400*U.card+10800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end Beam80
end ProximityPrize.SubmissionBinaryLower.ueX
end
end UnitGainShape68
