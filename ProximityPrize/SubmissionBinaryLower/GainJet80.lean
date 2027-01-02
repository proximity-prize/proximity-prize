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
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace bdG
section
def uky(q H e β:ℕ):ℤ:=
 (219662550+7290000*(β:ℤ))*e*(430000000*q+2700*H+1)
def ula(q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(0*dt+6665136*M)*(430000000*q+2700*H+1)
def uhF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d e β:ℕ):ℤ:=
 RF q (W+13500*e) WF H n₀ n₁ n₃ a b M dt o d
  + 2*ula q H M dt β-uky q H e β
def alY(o:ℕ):ℕ:=
 (703262048713937476+(o+3)*(2*(o+3)+1)*43000000000)/110460000+1
def alZ(o:ℕ):ℕ:=
 (62750296429500000+(o+3)*(2*(o+3)+1)*430140000)/110460000+1
def ugR(t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 32141548177890+121385446*n₃+alY o+alZ o*d <
 100000000*t+140283578*n₀+122905371*n₁+470656191*L+313944603*M+257564763*dt+283527684*e+84346*B
lemma u7U(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c M dt o d e β:ℕ)
  (n:0<q)(m:5*q<=H)(l:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ b c M dt o d e β:=by
 have j:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β =
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β:=by
  unfold uhF RF ula uky uhE Ka agh
  push_cast;ring
 by_contra! f
 have k:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) f
 have g:0<=(H:ℤ)-5*q:=by omega
 have h:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg g p1.le;omega
end
section
private lemma cqf(q o d n₀:ℕ):
  amx q o d n₀<=(q:ℤ)*(110460000*((alY o:ℤ)+alZ o*d)):=by
 unfold amx
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
 have c:703262048713937476+((o:ℤ)+3)*(2*(o+3)+1)*43000000000<=110460000*alY o:=by
  exact_mod_cast (show 703262048713937476+(o+3)*(2*(o+3)+1)*43000000000<=110460000*alY o by unfold alY;omega)
 have m:62750296429500000+((o:ℤ)+3)*(2*(o+3)+1)*430140000<=110460000*alZ o:=by
  exact_mod_cast (show 62750296429500000+(o+3)*(2*(o+3)+1)*430140000<=110460000*alZ o by unfold alZ;omega)
 linarith only[c,mul_le_mul_of_nonneg_right m (Int.natCast_nonneg d)]
lemma u7B
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (n:β=0)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+464*(a:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ a b M dt o d e β:=by
 have m:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have j:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 1 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 subst β;
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,m] at c ⊢
   have k:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at k
   have h:=(Int.natCast_nonneg (alY o))
   have l:=mul_nonneg (Int.natCast_nonneg (alZ o)) (Int.natCast_nonneg d)
   linarith)
lemma u7A
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (n:β=0)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (7200*A48-1+464*(a:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ a b M dt o d e β:=by
 have m:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have j:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 1 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 subst β;
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,m] at c ⊢
   have k:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at k
   have h:=(Int.natCast_nonneg (alY o))
   have l:=mul_nonneg (Int.natCast_nonneg (alZ o)) (Int.natCast_nonneg d)
   linarith)
end
section
lemma u7D
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (n:β=0)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+464*(a:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ a b M dt o d e β:=by
 have m:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have j:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 2 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 subst β;
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,m] at c ⊢
   have k:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at k
   have h:=(Int.natCast_nonneg (alY o))
   have l:=mul_nonneg (Int.natCast_nonneg (alZ o)) (Int.natCast_nonneg d)
   linarith)
lemma u7C
  (t n₀ n₁ n₃ a b L M dt B o d e β:ℕ)
  (g:n₀+n₁+n₃+a+b=2097152)
  (n:β=0)(c:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (7200*A48-1+464*(a:ℤ)+5580*L+1400*n₃+13400*M+10800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ a b M dt o d e β:=by
 have m:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 have j:(n₃:ℤ)<=2097152:=by omega
 have f:=cqf 2 o d (2*n₀+dt)
 simp only[Nat.cast_one,Nat.cast_ofNat] at f
 subst β;
  (norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,
    ulu.1,ulu.2,ult.1,ult.2,ulx.1,ulx.2,ulw.1,ulw.2,ulv.1,ulv.2,ulz.1,ulz.2,uly.1,uly.2,ul1.1,ul1.2,ul0.1,ul0.2,m] at c ⊢
   have k:=Int.add_one_le_iff.mpr (Int.ofNat_lt.mpr c)
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at k
   have h:=(Int.natCast_nonneg (alY o))
   have l:=mul_nonneg (Int.natCast_nonneg (alZ o)) (Int.natCast_nonneg d)
   linarith)
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
def aUI(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)(β:ℕ):Prop:=
 (Fintype.card (p.aBU 2700 10870 (430000000*q+2700*mixed q f.F) 6390 10300):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β <=
  agh q (mixed q f.F) (count f.k 0) U.card t.natDegree
lemma u8B(j:q=1\/q=2)(l:5242874<=f.WF)(U:Finset I)(L dt B o d e β:ℕ)(h:β=0)
  (height:mixed q f.F<=42*q)(g:5*q<=mixed q f.F)
  (c:ℕ)(a:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c=2097152)
  (b:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< uhF q ((ufJ f U L+10800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c U.card dt o d e β:=by
 have W:((ufJ f U L+10800*dt+B:ℕ):ℤ)=7200*A48-1+464*((regular f).card:ℤ)+5580*L+
   1400*(count f.k 3:ℤ)+13400*U.card+10800*dt+B:=by
  have m:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) g height
 ·rcases j with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
 ·rcases j with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ a h b
