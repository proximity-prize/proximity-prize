import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.BetaUniformSecond69
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
section ProofsBetaLocal9bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem PdL {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:A+4*R<=W-4):
 C6t W n0 n1 v den E i m:=by
 rcases (show l=1\/l=2 by omega) with ACX|AM1
 .exact O2r b AcM level ACX infty
 exact O2s b AcM level AM1 infty
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaLocal9bStep63
section ProofsBetaLocal2Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 3000000
theorem SYS {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l j:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),G04 p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=1\/h=2) (jl:l=5):
 SK.RA ulU 3997610 W n0 n1 v den E i m:=by
 subst l
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA
 rcases level with rfl|rfl
 .have data:=AcM _ _ (Rl9 (j:=j) trivial)
  simp only[SK.total,lK.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 rcases (show j=0\/j=1\/2<=j by omega) with sj|sj|sj
 .have data:=AcM _ _ (Rlz sj)
  simp only[SK.total,lK.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 .have data:=AcM _ _ (RmA sj)
  simp only[SK.total,lK.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 .have data:=AcM _ _ (Rl8 sj)
  simp only[SK.total,lK.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaLocal2Step63
section ProofsBetaUniform69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
section SteepReceipt76
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def DEp:SK:=⟨7344887,3640208,3965147,771437,155522,39378,942187⟩
def DZS (k:ℕ) (a H ρ τ y:ℤ):Prop:=
  8<=τ→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
  let j:=min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))-1
  4*j<=8*a+20*ρ-8*τ+12*y/\(1<=j->8<=8*a+20*ρ-8*τ+12*y)
private theorem K9 {k:ℕ} {a H ρ τ y D B:ℤ} (de:D=8*a+20*ρ-8*τ)
 (ht:8<=τ) (g:DZS k a H ρ τ y)
 (hb:B=if D+12*y<8 then 4 else D+12*y+4):
 4*a<=B \/3*a<=D+20*y-32*τ \/32*τ<=2*a+D+10*y-10*H \/
   12*a<=32*τ+4*D+40+5*B:=by
 by_cases ACX:a<4*(2*τ-ρ-y)
 .by_cases AM1:a-H-y<2*(2*τ-ρ-y)
  .by_cases BNz:D+12*y<4*a
   .have z:0<=(if k=4 then 0 else ubQ.ufX k):=by unfold ubQ.ufX;split_ifs<;>decide
    have h:=g ht ACX AM1 (de ▸ BNz)
    rw[<-de] at h
    have hh:4*min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))<=B:=by
     rcases h with ⟨lo,hi⟩
     split_ifs at hb<;>lia
    clear * - z hh de
    by_cases hg:a<=-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k)
    .rw[min_eq_left hg] at hh;lia
    .rw[min_eq_right (by lia)] at hh;lia
   .split_ifs at hb<;>lia
  .lia
 .lia
private theorem K7 {k:ℕ} {a H ρ τ y t D ex:ℤ}
 (Qm:64<=τ) (Lw:(64:ℤ)∣τ) (ha:0<=a) (y1:0<=y/\y<=1) (lo:4<=D)
 (de:D=8*a+20*ρ-8*τ) (tt:2*t=a+H+y)
 (az:(a+y+ρ-2*τ)%2=0) (sz:t%2=0) (rz:(a+y+ρ-2*τ+t)%4=0)
 (uz:(a+y+ρ-2*τ+3*t)%8=0) (hp:0<=ex)
 (OJ:a<=D\/4*a<=D+4*H+16) (mh:-1<=H) (slope:DZS k a H ρ τ y)
 (cc:a<=D \/4*a<=D+12*y \/4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ/\ 4*a<=3*D+24*τ+45) \/(492<=D/\2*a<=5*D+100)):
  771437*(a%2)+39378<=514690*D+139825*H-257345*a+427658*y+10000*ex:=by
 let B:ℤ:=if D+12*y<8 then 4 else D+12*y+4
 have MG:=K9 de (by omega) slope (rfl:B=(if D+12*y<8 then 4 else D+12*y+4))
 clear slope az sz rz uz Lw tt
 dsimp[B] at MG
 split_ifs at MG<;>rcases MG with h|h|h|h<;>rcases cc with b|b|b|b|b<;>lia
private theorem LP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (Qw:Bum a H ρ τ) (slope:DZS 0 a H ρ τ y):
 771437*(a%2)<=514690*(8*a+20*ρ-8*τ)+139825*H-257345*a+427658*y+7344887+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   clear * - ha tt hn mn mh d OJ hrz az sz hru
   lia
 have Qm:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by lia:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . lia
 have K2:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy;lia
 have cc:=CqB s (by omega) (by omega) rfl (by omega) (by omega) K2 Qw (by omega)
 by_cases good:4<=8*a+20*ρ-8*τ
 . have h:=K7 (ex:=0) Qm dv ha (by omega) good rfl tt az sz hrz hru (by decide) K2 (by omega) slope cc
   clear * - h hn mn;lia
 have guard:=K9 (D:=8*a+20*ρ-8*τ)
   (B:=if 8*a+20*ρ-8*τ+12*y<8 then 4 else 8*a+20*ρ-8*τ+12*y+4)
   rfl (by omega) slope rfl
 clear * - Qm mh d cc hy K2 ha hn mn good guard
 split_ifs at guard<;>rcases guard with h|h|h|h<;>
   rcases cc with c|c|c|c|c<;>lia
private theorem Lg {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (Qw:Bum a H ρ τ) (slope:DZS 2 a H ρ τ y):
 771437*(a%2)+(if 1<=a then 39378 else 0)<=514690*(8*a+20*ρ-8*τ)+139825*H-257345*a+427658*y+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by lia)
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by lia)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,OJ,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d OJ hrz az sz hru z0
   lia
 have Qm:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by lia:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . lia
 have K2:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy;lia
 have cc:=CqB s (by lia) (by lia) rfl (by lia) (by lia) K2 Qw (by lia)
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (by lia)
   have KX:1<=a->1<=i:=fun aa=>s.two rfl aa (by linarith only[hH,aa]) (by linarith only[Qm])
   have Kj:=s.AJO (by lia) (by lia) (Or.inr ⟨rfl,de⟩)
   have K5:2*a<=τ:=by
    by_contra! ZU
    have LI:2<=a:=by clear * - Qm ZU;lia
    have high:3<=t:=by clear * - hH tt hy LI;lia
    have q:3<=t+AIO (a+y+ρ-2*τ) t:=by
     unfold AIO
     clear * - ZU Qm de hy hH tt
     lia
    rcases Kj.plus (by lia) LI high q with lo|⟨k,_⟩<;>lia
   have L8:2*a<=H+9:=by
    clear * - cc hH de hy K5 Qm
    rcases cc with c|c|c|c|c<;>lia
   have K4:a%2=1:=by clear * - az de hy dv;lia
   have K8:=KX (by clear * - K4 ha;lia)
   have L5:=Kj.ABc (by lia)
   unfold BbH AIO at L5
   have Lx:=Kj.tip (by lia)
   have K3:5<=a ->3*a>=2*t+3 ->a+y+ρ-2*τ<= -5 ->False:=by
    intro mZ hh2 Vw
    rcases Lx mZ hh2 Vw with q|⟨q,_⟩ <;> clear * - q mZ <;> lia
   have BJr:(τ-a-5)%10=0:=by clear * - az de hy dv;lia
   clear * - ha hn mn tt de dv Qm hy hH hru az sz L8 K4 K8 BJr L5 K3 K5
   by_contra! no
   have u5Z:a<=39:=by
    by_contra! ZU
    apply K3 (by lia) _ (by clear * - de hy K5 Qm;lia)
    clear * - ZU no mn Qm K8 K4 de hy tt
    lia
   have nn:139825*H<257345*a+231156:=by clear * - no mn K8 de hy;lia
   have d8:(8:ℤ)∣3*a+5-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t,?_⟩
    clear * - hu de hy
    lia
   obtain ⟨r,dr⟩:=d8
   rw [ite_eq_left (show 1<=a by clear * - ha K4;lia)] at no
   have K6:r=1\/r=2\/r=3\/r=4\/r=5\/r=6\/r=7\/r=8:=by
    clear * - ha K4 L8 nn tt hy hH dr u5Z sz
    lia
   have pair:(a=7/\t=10)\/(a=11/\t=14)\/(a=17/\t=24)\/(a=21/\t=28)\/(a=3/\t=6)\/(a=27/\t=38)\/(a=37/\t=52)\/(a=33/\t=48):=by
    clear * - K4 L8 nn tt hy hH dr K6
    have av:a=7\/a=11\/a=17\/a=21\/a=3\/a=27\/a=37\/a=33:=by rcases K6 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>lia
    rcases av with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp<;>lia
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   . clear * - L5 de dv Qm hy
     lia
   . exact K3 (by decide) (by decide) (by clear * - de Qm hy;lia)
   . exact K3 (by decide) (by decide) (by clear * - de Qm hy;lia)
   . exact K3 (by decide) (by decide) (by clear * - de Qm hy;lia)
   . have bound:τ<=127:=by clear * - no mn K8 tt de hy;lia
     have choice:τ=64:=by clear * - bound dv Qm;lia
     clear * - choice BJr
     rcases choice with rfl<;>lia
   . exact K3 (by decide) (by decide) (by clear * - de Qm hy;lia)
   . exact K3 (by decide) (by decide) (by clear * - de Qm hy;lia)
   . exact K3 (by decide) (by decide) (by clear * - de Qm hy;lia)
 have good:4<=8*a+20*ρ-8*τ:=by clear * - de d;lia
 have h:=K7 (ex:=0) Qm dv ha (by lia) good rfl tt az sz hrz hru (by decide) K2 (by lia) slope cc
 clear * - h hn mn;lia
private theorem LR {l:ℕ} {h a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (level:64∣h) (AGG:0<h) (h5:¬(5:ℤ)∣h) (L9:h∣τ) (jl:l=4) (Qw:Bum a H ρ τ) (slope:DZS 1 a H ρ τ y):
 771437*(a%2)<=514690*(8*a+20*ρ-8*τ)+139825*H-257345*a+427658*y+650*τ+10000*W5 h τ+3640208+155522*i+942187*m:=by
 have dv:64∣τ:=level.trans L9
 have hq0:0<=W5 h τ:=by have ht:=s.ht;unfold W5;split_ifs<;>lia
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by lia)
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by lia)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=fun hh=>lt_irrefl _ (pos hh).1
   have FHk:8*a+20*ρ-8*0= -4→a=7->5<=H:=fun eq=>(first eq).1 rfl
   have dk:8*a+20*ρ-8*0= -4 \/ 0<=8*a+20*ρ-8*0:=by clear * - ex d;lia
   clear * - ha hn mn mh OJ dk FHk tt hru sz az hq0
   rcases dk with dk|dk
   . have alt:a<=2 \/ a=7:=by clear * - ha OJ dk;lia
     rcases alt with alt|rfl<;>lia
   .lia
 have Qm:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by lia:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . lia
 have K2:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy;lia
 have cc:=CqB s (by lia) (by lia) rfl (by lia) (by lia) K2 Qw (by lia)
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have KX:2<=a->1<=i:=fun aa=>s.one rfl aa (by linarith only[hH,aa]) (by linarith only[Qm])
   have steps:=s.A9G (by lia) (by lia)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym (by lia) (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (by clear * - de aa hy;lia) (by clear * - de hy;lia) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have DQl:2<=a->3<=t→t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by lia) (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia)
      (by clear * - de aa hy;lia) (by clear * - de hy;lia) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.Kw (by lia) (by clear * - de aa Qm hy;lia) (by clear * - de aa Qm hy mh OJ;lia) (by clear * - de aa hy;lia)
    rw[de,hy] at b
    rw[hy];clear * - b;lia
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear * - aa hH tt hy;lia)
    clear * - de aa b Qm hy st tt hH
    omega
   have AJO:=s.AJO (by lia) (by lia) (Or.inl ⟨rfl,de⟩)
   have ABY:5<=a->3*a>=2*t+3→a+y+ρ-2*τ<= -5->1<=m:=by
    intro hi he ht'
    rcases AJO.tip (by lia) hi he ht' with le|⟨_,b⟩
    .clear * - le hi;lia
    exact b
   have odd:=AJO.odd (by lia)
   simp only [AIO] at odd
   have ABc:=AJO.ABc (by lia)
   simp only [BbH,AIO] at ABc
   have BXA:4*a<=τ+4:=by clear * - ha hH mh Qm de hy tt DQl;lia
   have BJr:(τ-a-1)%10=0:=by clear * - az hy de dv;lia
   clear * - ha hn mn tt mh de dv L9 AGG h5 level hq0 Qm hy hH hru DQl tip ABc KX BXA BJr odd az sz hrz ABY
   by_contra! no
   have u5Z:a<=35:=by
    clear * - ha hn mn mh de Qm hy hH no tip tt KX BXA dv hq0 ABY BJr sz
    by_contra! high
    have BnX:128<=τ:=by clear * - high dv BXA;lia
    have px:=KX (by lia)
    have tx:=tip (by lia)
    by_cases low:3*a>=2*t+3
    .have pm:=ABY (by lia) low (by clear * - BXA de hy Qm;lia)
     clear * - high px tx tt hy de no pm BnX hq0
     lia
    have ae:a%2=1:=by clear * - dv BJr;lia
    clear * - high px tx tt hy de no mn BnX hq0 low ae sz
    lia
   have d8:(8:ℤ)∣3*a+3-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t,?_⟩
    clear * - hu de hy
    lia
   obtain ⟨r,dr⟩:=d8
   have L7:a%2=1:=by clear * - dv BJr;lia
   have ZU:2<=a:=by clear * - no ha L7 hn mn tt de Qm hy hH dr hq0;lia
   have px:=KX ZU
   have tx:=tip ZU
   have nn:139825*H<257345*a+668462:=by clear * - no mn px hq0 de hy Qm;lia
   have K6:r=1\/r=2\/r=3\/r=4\/r=5\/r=6\/r=7:=by
    clear * - ha L7 tx nn tt hy hH dr u5Z sz
    lia
   have pair:(a=3/\t=4)\/(a=9/\t=14)\/(a=13/\t=18)\/(a=5/\t=10)\/(a=19/\t=28)\/(a=29/\t=42)\/(a=15/\t=24)\/(a=25/\t=38)\/(a=35/\t=52):=by
    clear * - L7 tx nn tt hy hH dr K6 u5Z
    have av:a=3\/a=9\/a=13\/a=5\/a=19\/a=29\/a=15\/a=25\/a=35:=by rcases K6 with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>lia
    rcases av with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp<;>lia
   have hqb:(5:ℤ)∣τ->64<=W5 h τ:=by
    intro h5t
    have UA:τ≠h:=by intro heq;exact h5 (heq ▸ h5t)
    rcases L9 with ⟨q,hq⟩
    rcases level with ⟨q0,hq0x⟩
    have h64:64<=h:=by clear * - AGG hq0x;lia
    have Hr1:2<=q:=by
     by_contra hlt
     rcases (show q<=0 \/q=1 by lia) with hq00|rfl
     . linarith only[mul_nonpos_of_nonneg_of_nonpos AGG.le hq00,hq,Qm]
     . exact UA (by linarith)
    have hge:64<=τ-h:=by linarith only[mul_le_mul_of_nonneg_left Hr1 AGG.le,hq,h64]
    unfold W5;split_ifs
    . exact Qm
    . lia
    . exact le_trans hge (le_max_right _ _)
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   . clear * - ABc de dv Qm hy
     lia
   . have L6:=hqb (by clear * - BJr;lia)
     clear * - no mn px tt de hy L6 Qm;lia
   . have pm:=ABY (by decide) (by decide) (by clear * - de Qm hy;lia)
     clear * - no pm px tt de Qm hy hq0
     lia
   . have bound:τ<=127:=by clear * - no mn px tt de hy hq0;lia
     have choice:τ=64:=by clear * - bound dv Qm;lia
     clear * - choice BJr
     rcases choice with rfl<;>lia
   . have L6:=hqb (by clear * - BJr;lia)
     clear * - no mn px tt de hy L6 Qm;lia
   . have pm:=ABY (by decide) (by decide) (by clear * - de Qm hy;lia)
     clear * - no pm px tt de Qm hy hq0
     lia
   . have FRa:256<=τ:=by clear * - dv Qm BJr;lia
     clear * - no mn px tt de hy hq0 FRa;lia
   . have FRa:256<=τ:=by clear * - dv Qm BJr;lia
     clear * - no mn px tt de hy hq0 FRa;lia
   . have FRa:256<=τ:=by clear * - dv Qm BJr;lia
     clear * - no mn px tt de hy hq0 FRa;lia
 have D69:-4<=8*a+20*ρ-8*τ:=by clear * - d de;lia
 by_cases good:4<=8*a+20*ρ-8*τ
 . have h:=K7 (ex:=0) Qm dv ha (by lia) good rfl tt az sz hrz hru (by decide) K2 (by lia) slope cc
   clear * - h hn mn hq0 Qm;lia
 have guard:=K9 (D:=8*a+20*ρ-8*τ)
   (B:=if 8*a+20*ρ-8*τ+12*y<8 then 4 else 8*a+20*ρ-8*τ+12*y+4)
   rfl (by lia) slope rfl
 clear * - Qm mh D69 cc hy OJ ha hn mn good hq0 guard
 split_ifs at guard<;>rcases guard with h|h|h|h<;>
   rcases cc with c|c|c|c|c<;>lia
private theorem Lo {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (Qw:Bum a H ρ τ) (slope:DZS 3 a H ρ τ y):
 771437*(a%2)<=514690*(8*a+20*ρ-8*τ)+139825*H-257345*a+427658*y-3965147:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 lia
private theorem Lq {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:64∣τ) (except:¬(a=10/\8*a+20*ρ-8*τ=0/\0<τ)) (jl:l=4) (Qw:Bum a H ρ τ) (slope:DZS 4 a H ρ τ y):
 771437*(a%2)<=514690*(8*a+20*ρ-8*τ)+139825*H-257345*a+427658*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by lia)
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by lia)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,AwT,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 . subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>AwT e rfl
   have Qw:=Qw.1
   unfold EX9 at Qw
   have uhy:a<=8*a+20*ρ+20:=by clear * - Qw;lia
   clear * - ha tt mh yl yh d OJ z0 uhy sz az hrz hru
   by_cases A4H:8<=8*a+20*ρ
   .clear * - ha mh yl yh OJ uhy A4H
    lia
   have Ls:8*a+20*ρ=0\/8*a+20*ρ=4:=by clear * - d A4H;lia
   obtain hz|hz:=Ls
   .have aa:a=0:=z0 (by lia)
    lia
   .have Fm9:a=3\/a=8\/a=13\/a=18\/a=23:=by clear * - ha hz uhy;lia
    clear * - Fm9 hz tt sz OJ yl yh az hrz hru mh
    rcases Fm9 with rfl|rfl|rfl|rfl|rfl<;>lia
 have Qm:64<=τ:=by clear * - dv ht zero;lia
 have hy:=yu (by lia)
 have K2:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy;lia
 have cc:=CqB s (by lia) (by lia) rfl (by lia) (by lia) K2 Qw (by lia)
 by_cases de:8*a+20*ρ-8*τ=0
 . obtain ⟨hH,ho⟩:=pos (by lia) de
   have K5:2*a<=τ:=by
    by_contra! ZU
    have steps:=s.A9G (by lia) (by lia)
    have aa:3<=a:=by clear * - Qm ZU;lia
    have th:3<=t:=by clear * - hH tt hy aa;lia
    apply steps.Cym (by lia) (by clear * - aa de Qm hy;lia)
      (by clear * - hH de Qm hy ha;lia) (by clear * - de aa hy;lia) (by clear * - de hy;lia) _ th _
    .unfold ufA
     clear * - de aa th Qm hy
     lia
    .unfold AIO
     clear * - de tt hH Qm ZU hy
     lia
   have HeW:a=2->128<=τ:=by clear * - dv de Qm;lia
   have LC:a=2->H=2->256<=τ:=by clear * - dv de Qm tt hy hru;lia
   have UA:3<=a→a≠H:=fun ha3 eq=>ext1 de eq (jl▸by decide) jl.le (by linarith only[Qm]) ha3
   clear * - LC HeW de hH ho cc hy Qm ha K5 tt hrz hru dv UA except
   by_cases odd:a%2=1
   .lia
   rcases (show a=0\/a=2\/4<=a by clear * - ha odd;lia) with h|h|h
   .clear * - h hH hy de;lia
   .clear * - h hH hy de tt hru;lia
   clear LC HeW ho dv ha
   lia
 have good:4<=8*a+20*ρ-8*τ:=by clear * - de d;lia
 have h:=K7 (ex:=0) Qm dv ha (by lia) good rfl tt az sz hrz hru (by decide) K2 (by lia) slope cc
 clear * - h;lia
def LK9 (p:lK) (r:SK) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},YC k l a H ρ τ y t φ i m ->h∣τ ->
  Bum a H ρ τ ->DZS k a H ρ τ y ->
  r.den*(a%2)+r.pen k a<=p.eval (8*a+20*ρ-8*τ) H a y τ (W5 h τ) φ+r.node k+(r.i*i+r.m*m)
private theorem LL {h:ℤ} {l:ℕ} (level:64∣h) (AGG:0<h) (h5:¬(5:ℤ)∣h) (jl:l=4):
 LK9 ⟨514690,139825,-257345,427658,650,10000,0⟩ DEp h l:=by
 intro k a H ρ τ y t φ i m row dv Qw slope
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 have dw:=level.trans dv
 have hq0:0<=W5 h τ:=by have ht:=row.ht;unfold W5;split_ifs<;>lia
 have Mc:=row.ht
 interval_cases k
 .have c:=LP row dw jl Qw slope;simp [DEp,SK.pen,SK.node,lK.eval];lia
 .have c:=LR row level AGG h5 dv jl Qw slope;simp [DEp,SK.pen,SK.node,lK.eval];lia
 .have c:=Lg row dw jl Qw slope;simp [DEp,SK.pen,SK.node,lK.eval];lia
 .have c:=Lo row dw jl Qw slope;simp [DEp,SK.pen,SK.node,lK.eval];lia
 .by_cases except:a=10/\8*a+20*ρ-8*τ=0/\0<τ
  .obtain ⟨rfl,de,ht⟩:=except
   have Qm:64<=τ:=by clear * - dw ht;omega
   have hqb:(5:ℤ)∣τ->64<=W5 h τ:=by
    intro h5t
    have UA:τ≠h:=by intro heq;exact h5 (heq ▸ h5t)
    rcases dv with ⟨q,hq⟩
    rcases level with ⟨q0,hq0x⟩
    have h64:64<=h:=by clear * - AGG hq0x;lia
    have Hr1:2<=q:=by
     by_contra hlt
     rcases (show q<=0 \/q=1 by lia) with hq00|rfl
     . linarith only[mul_nonpos_of_nonneg_of_nonpos AGG.le hq00,hq,Qm]
     . exact UA (by linarith)
    have hge:64<=τ-h:=by linarith only[mul_le_mul_of_nonneg_left Hr1 AGG.le,hq,h64]
    unfold W5;split_ifs
    . exact Qm
    . lia
    . exact le_trans hge (le_max_right _ _)
   have AFp:=hqb (by clear * - de;omega)
   have hH:=((row.out rfl).2.2.2.2.2.1 ht de).1
   have hy:=(row.out rfl).2.1 ht
   have cc:=CqB row (by omega) (by omega) rfl (by omega) (by omega) (by clear * - hH de;omega) Qw (by omega)
   simp [DEp,SK.pen,SK.node,lK.eval]
   clear * - AFp hy de hH cc hi hm Qm
   rcases cc with c|c|c|c|c<;>lia
  have c:=Lq row dw except jl Qw slope;simp [DEp,SK.pen,SK.node,lK.eval];lia
theorem OJI {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B) (O1:8*U+256<=S)
 (AcM:∀ (p:lK) (r:SK),LK9 p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (AGG:0<h) (h5:¬(5:ℤ)∣h) (jl:l=4):
 SK.RA DEp 4116870 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (LL level AGG h5 jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,O1]
end SteepReceipt76
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaHigh65
end ProofsBetaUniform69
section ProofsBetaMarkedPayer70
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADO
open ubl (wY N)
open udo (AQc)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (MG)
open udH (AOD)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem MP:
  PU 1048575 1830 8304 1831=
   ![1677196,2046179120,0,2145571247664440,2945332930231360010,0,0,0]:=
 AGC (by decide+kernel)
private theorem MZ:
  PU 1048575 1830 8304 8305=
   ![13527853,62099385086,0,65115850853073590,365448865513990948655,0,0,0]:=AGB MP (by decide+kernel)
private theorem MT:
  PU 1048575 1830 8304 10135=
   ![15202303,77026270221,1022252335,80767807390676910,505304901919884445570,9882189317635527635,9424400467825,935617077985]:=AI6 MZ (by decide+kernel)
theorem ufc:
  PU 1048575 1830 8304 10135=
   ![15202303,77026270221,1022252335,80767807390676910,505304901919884445570,9882189317635527635,9424400467825,935617077985]:=
 MT
private theorem M9:
  PU 1048575 1829 8300 1830=
   ![1675365,2042828390,0,2142057757630055,2938903243468435460,0,0,0]:=
 AGC (by decide+kernel)
private theorem MM:
  PU 1048575 1829 8300 8300=
   ![13512230,61990632800,0,65001815944991170,364589724729279543845,0,0,0]:=AGB M9 (by decide+kernel)
private theorem MN:
  PU 1048575 1829 8300 8301=
   ![13514059,62005813500,0,65017734045821964,364721844966175134045,0,0,0]:=AG9 MM (by decide+kernel)
private theorem M5:
  PU 1048575 1829 8300 10129=
   ![15186679,76909135556,1020576056,80644982931210844,504289177888907282036,9861167174004443991,9404352167324,933570902524]:=AI6 MN (by decide+kernel)
private theorem M8:
  PU 1048575 1829 8300 10130=
   ![15186680,76909145685,1020577885,80644993552225190,504289285469161592670,9861186599839682825,9404370693265,933574247765]:=AG9 M5 (by decide+kernel)
theorem ufa:
  PU 1048575 1829 8300 10130=
   ![15186680,76909145685,1020577885,80644993552225190,504289285469161592670,9861186599839682825,9404370693265,933574247765]:=
 M8
open ucT.Weighted udo
abbrev base:ℕ:=2790
abbrev Asi:ℕ:=1830
abbrev AJv:ℕ:=820
abbrev Au4:ℕ:=786
abbrev AiA:ℕ:=318
abbrev CiJ:ℕ:=8304
abbrev DzT:ℕ:=15624
abbrev CLl:ℕ:=16880081291
abbrev CL3:ℕ:=180499019
abbrev AZz (q:ℕ):=876282481*q
abbrev Bci (q:ℕ):=876359341*q
abbrev BYl (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):AQc:=
 ⟨true,660,11023658089,98,178,427907,6777409237,(if q=1 then 17798970174 else 32210316502),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e base DzT CLl CL3 q (Bci q)
   (BYl q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  AZz q+Asi*H<=Bci q:=by
 simp only[AZz,Asi,Bci]
 omega
def AWV (nReg ADw nFinite:ℕ):ℕ:=
 2*(base*ACO+(AJv*nReg+Au4*ADw)+AiA*nFinite)-1
theorem ufw {W WF nReg ADw nFinite:ℕ}
  (wf:WF<=5671550) (three:nFinite<=45000) (hv:ADw<=96471)
  (raw:W+2*AJv*nReg<=AWV nReg ADw nFinite+Asi*(WF-1048574)):
  W<=CLl:=by
 have CPN:=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left Asi (Nat.sub_le_sub_right wf 1048574))
  (AWV nReg ADw nFinite))
 have pos:1<=2*(base*ACO+(AJv*nReg+Au4*ADw)+AiA*nFinite):=
  (by decide:1<=2*(base*ACO)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold AWV at CPN
 zify [pos] at CPN three hv ⊢
 norm_num[base,ACO,AJv,Au4,AiA,Asi,CLl] at CPN ⊢
 lia
theorem ufv (W WF nReg ADw nFinite AGy fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*AJv*nReg<=AWV nReg ADw nFinite+Asi*(WF-1048574))
  (full:nFinite<=fitFinite+45000) (wf:1048574<=WF)
  (O1:G<82995) (Ii6:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*AGy+2*Au4*ADw+2*AiA*fitFinite+Asi*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(AGy-(ACO:ℤ))<=CL3:=by
 have sp:1<=2*(base*ACO+(AJv*nReg+Au4*ADw)+AiA*nFinite):=by
  simp only[base,ACO,AJv,Au4,AiA]
  lia
 unfold AWV at raw
 zify [sp,wf] at raw
 simp only[base,ACO,Au4,AiA,Asi,CL3] at raw order ⊢
 lia
open uld (BW8 FWl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (yY)
open ubx (Tg)
open udD (VJ)
open ucg (count)
open ucu (VF)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def ABd {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then AJv else 0)+(if i∈three f then Au4 else 0)+
  (if i∈uhD f then AiA else 0)
noncomputable def ATl {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then AJv else 0)+(if i∈uhD f then AiA else 0)
noncomputable def W {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (marks:Bool:=true):ℕ:=
 AWV (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full:∀ i,i ∉ A->(i∈F↔i∈M)) (many:ACO<=A.card):
  AWV R.card B.card F.card<
   ∑ i,if i∈A then 2*(base+(if i∈R then AJv else 0)+
     (if i∈B then Au4 else 0)+(if i∈F then AiA else 0))
    else 2*((if i∈R then AJv else 0)+(if i∈M then AiA else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then AJv else 0)+
     (if i∈B then Au4 else 0)+(if i∈F then AiA else 0))
    else 2*((if i∈R then AJv else 0)+(if i∈M then AiA else 0)))=
   ((if i∈A then 2*base else 0)+(if i∈R then 2*AJv else 0)+
    (if i∈B then 2*Au4 else 0)+(if i∈F then 2*AiA else 0)):=by
  by_cases hi:i∈A
  .simp only[ite_eq_left hi];split_ifs<;>rfl
  .have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,AWV,base,ACO,AJv,Au4,AiA]
 dsimp only[ACO] at many
 lia
theorem upI {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[<-d.ARs]
 exact d.BO1 i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem CxD {Kc Kl:I->K} {q:ℕ} {marks:Bool} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (many:ACO<=Az.card):
  W f marks<∑ i,if i∈Az then 2*ABd f i marks else 2*ATl f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem BfO (k r t b l:ℕ) (hk:k<=3)
  (eq:ALw (2790+r+t+b) k Asi<=l+2*r):
  (2*2790:ℤ)+2*t+2*b+Asi*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[ALw,Asi] at eq ⊢<;>lia
theorem Dzr {Kc Kl:I->K} {q:ℕ} {marks:Bool} {f:Model Kc Kl q}
  {Az:Finset I} (ACC:three f ⊆ Az) (Kw:∀ i,f.k i<=3)
  (L:I->ℕ) (low:∀ i,ALw (ABd f i marks) (f.k i) Asi<=
   L i+(if i∈regular f then 2*AJv else 0)):
  (2*base:ℤ)*Az.card+2*Au4*(three f).card+
   2*AiA*(Az ∩ uhD f).card+Asi*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*Au4:ℤ) else 0)+
    (if i∈uhD f then (2*AiA:ℤ) else 0)+Asi*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=BfO (f.k i) (if i∈regular f then AJv else 0)
   (if i∈three f then Au4 else 0) (if i∈uhD f then AiA else 0)
   (L i) (Kw i) (by simpa only [ABd,base,Asi,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,Asi,AJv,Au4,AiA,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<-Finset.sum_filter,<-Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr ACC,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <-Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Ayx (LG AyX Ata:ℕ):=Fin LG ⊕ Fin AyX ⊕ Fin Ata
def ui7 {LG AyX Ata:ℕ}:Ayx LG AyX Ata->ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def CLv {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (sS (ABd f i marks) s q T))+
  (regular f).card*Fintype.card (ubo.ATL 3610 s 820 J (T+s*H))+
  Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>318))+
  Fintype.card (AJh wY (W f marks-f.WF) (s-1) q (T-UT q f.F) (J-4) d.natDegree (AND d))<
 Fintype.card (AJh wY (W f marks) s q T J d.natDegree (AND d))+
  (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
  Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>318) ui7)
def AYk {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 CLv f d Asi CiJ (AZz q) (UT q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
  (i:I) (UZ:i∈regular f):f.k i=2/\
   yN (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\ABd f i marks=3610/\ATl f i marks=820:=by
 have h:=(Finset.mem_filter.mp UZ).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | ACX
  .exact h.2 (ukj.mp ht).2.1
  .exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp ACX).1)
 exact ⟨h.1,h.2,by simp[ABd,base,AJv,UZ,hn,hs],
  by simp[ATl,AJv,UZ,hs]⟩
private theorem uyf {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
  (i:I) (UZ:i∈uhD f):ATl f i marks=318:=by
 have ex:yY f i:=by
  rcases Finset.mem_union.mp (u2y UZ) with ht | ACX
  .exact (ukj.mp ht).2.1
  .exact (uir.mp ACX).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[ATl,hr,UZ,AiA]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h:∀ i,m i=3610):
  (∑ i,Fintype.card (ubo.ATL (m i) s 820 J T))=
   Fintype.card R*Fintype.card (ubo.ATL 3610 s 820 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (i:I) (hi:i∈Ccd f):
  ∃ L:AEG K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=
    (X:AEG K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=GAf f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (vK:4<=J+s)
  (height:UT q f.F<=H) (wf:wY-1<=f.WF) (AN3:CLv f d s J T H marks):
  ∃ (Q:Nd (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q wY+2*AJv*(regular f).card<=W f marks+s*(f.WF-(wY-1))/\
   (∀ i,ALw (ABd f i marks) (f.k i) s<=YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+
    (if i∈regular f then 2*AJv else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=wY->ABm (ZG f.F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
    W f marks<(∑ i,if i∈AGy then 2*ABd f i marks else 2*ATl f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨AdM,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨Af5,mem₂,onto₂⟩:=enum (uiB f)
 let e:Ayx (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim AdM (Sum.elim Af5 e₄)
 have tails (i:Ayx (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:AEG K,L≠0/\Bounds L 0 (ui7 i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (Tg Kc Kl q (e i)) f.fc).coeff 0=
     (X:AEG K)^r*L:=by
  cases i with
  | inl a=>exact ⟨1,by decide,uyg f height (AdM a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=FWq f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (Af5 b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (sS (ABd f i marks) s q T))+
    (∑ j,Fintype.card (ubo.ATL (ABd f (r j) marks) s 820 J (T+s*H)))+
    Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>318))+
    Fintype.card (AJh wY (W f marks-AAE wY f.F) (s-1) q (T-UT q f.F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh wY (W f marks) s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>318) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact AN3
 have cover (i:I) (hi:i∈regular f):∃ j,r j=i/\(820:ℕ)=AJv:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have Ya (i:I) (non:ATl f i marks≠0):
   (∃ j,r j=i/\820=ATl f i marks)\/(∃ j,e j=i/\318=ATl f i marks):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  .have Bfi:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with AM1 | ACX
   .obtain ⟨j,hj⟩:=onto₂ i AM1
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,Bfi⟩
   .by_cases t:i∈uh6 f
    .obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,Bfi⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨ACX,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,Bfi⟩
  .simp[ATl,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
 obtain ⟨Q,E,qn,qd,XC,AAq,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) AJv f.k
  (fun i=>ABd f i marks) (fun i=>ATl f i marks)
  (fun _=>820) (fun _=>318) er cover Ya f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=>exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at XC
 exact ⟨Q,E,qn,qd,XC,AAq,wt,ord,van⟩
noncomputable def uo2 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=Asi
 let H:=UT q f.F
 let lhs:=
  (∑ i,Fintype.card (sS (ABd f i marks) s q T))+
  (regular f).card*Fintype.card (ubo.ATL 3610 s 820 J (T+s*H))+
  Fintype.card (ud2 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>318))+
  DZJ wY (W f marks-f.WF) (s-1) q (T-H) (J-4) MW h
 let rhs:=DZJ wY (W f marks) s q T J MW h+
  (∑ i,Fintype.card (sS (ABd f i marks-f.k i) (s-1) q (T-H)))+
  Fintype.card (ud7 (Ayx (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=>318) ui7)
 (rhs:ℤ)-lhs
theorem uzW {Kc Kl:I->K} {q:ℕ} {marks:Bool}
  (f:Model Kc Kl q) (d:K[X][X]):
  AYk f d marks↔
   0<uo2 f d.natDegree (AND d) CiJ (AZz q) marks:=by
 unfold AYk CLv uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def AMd (q T H m k:ℕ):ℤ:=
 (Qc m 1830:ℤ)*(T+1)-q*Sv m 1830 -
  ((Qc (m-k) 1829:ℤ)*((T:ℤ)-H+1)-q*Sv (m-k) 1829)
def CiE (q T H n₀ LG Lc nReg nFin nSh:ℕ):ℤ:=
 let c:=AMd q T H 2790 2
 let a:=AMd q T H 2790 1
 2097152*c+(n₀:ℤ)*(AMd q T H 2790 0-c)+LG*(a-c)+
  Lc*(AMd q T H 3576 3-c)+nReg*(AMd q T H 3610 2-c)+
  nFin*(AMd q T H 3108 2-c)+nSh*(AMd q T H 3108 1-a)
theorem uzF {Kc Kl:I->K} {q:ℕ} {marks:Bool} (f:Model Kc Kl q) (T H:ℕ)
  (Kw:∀ i,f.k i<=3):
  (∑ i,AMd q T H (ABd f i marks) (f.k i))=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=AMd q T H 2790 2
 let a:=AMd q T H 2790 1
 have term (i:I):
   AMd q T H (ABd f i marks) (f.k i)=
   c+(if f.k i=0 then AMd q T H 2790 0-c else 0)+
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then AMd q T H 3576 3-c else 0)+
    (if i∈regular f then AMd q T H 3610 2-c else 0)+
    (if i∈uiB f then AMd q T H 3108 2-c else 0)+
    (if i∈uno f then AMd q T H 3108 1-a else 0):=by
  have hi:=Kw i
  by_cases deep:i∈uiB f
  .obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[ABd,ur5,three,kd,nr,deep,ns,c,base,AiA]
  by_cases sh:i∈uno f
  .obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[ABd,ur5,three,regular,kd,deep,sh,c,a,base,AiA]<;>ring
  interval_cases k:f.k i<;>
   simp[ABd,ur5,regular,three,deep,sh,k,c,a,base,AJv,Au4]<;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.AsL,count,CiE]
 rfl
private theorem FEO (q T H m k:ℕ) (height:H<=T)
  (p:q*(1830+2*m)<=T+1) (c:q*(1829+2*(m-k))<=T-H+1):
  (Fintype.card (sS m 1830 q T):ℤ)-Fintype.card (sS (m-k) 1829 q (T-H))=
   AMd q T H m k:=by
 have a:=udb m 1830 q T p
 have b:=udb (m-k) 1829 q (T-H) c
 unfold AMd
 zify [height] at a b
 omega
theorem uzG {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (H:ℕ) (height:H<=42*q) (Kw:∀ i,f.k i<=3):
  let T:=AZz q
  ((∑ i,Fintype.card (sS (ABd f i marks) 1830 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (sS (ABd f i marks-f.k i) 1829 q (T-H)):ℕ):ℤ)=
   CiE q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have Yw:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have vK (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(1830+2*m)<=T+1/\q*(1829+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>lia
 have eq (i:I):(Fintype.card (sS (ABd f i marks) 1830 q T):ℤ) -
   Fintype.card (sS (ABd f i marks-f.k i) 1829 q (T-H))=
   AMd q T H (ABd f i marks) (f.k i):=by
  have upper:ABd f i marks<=12000:=by unfold ABd;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=vK (ABd f i marks) (f.k i) upper
  exact FEO q T H _ _ h p c
 rw[<-uzF (marks:=marks) f T H Kw]
 simp only[Nat.cast_sum,<-Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1))=683064:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*(i:ℤ)+10134+5*i+1))=7831854944:=by
 decide+kernel
private theorem uzZ (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=>318)):ℤ) -
   Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=>318) (fun _=>3))<=
   n*(2049192*((T:ℤ)+1)+7831854944*H):=by
 have single:
   (∑ i:Fin 318,(((ugH 1830 10134 T H i.val).card:ℤ)-(ugN 1830 10134 T H 3 i.val).card))<=
    2049192*((T:ℤ)+1)+7831854944*H:=by
  have ACa:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H))=
    2049192*((T:ℤ)+1)+7831854944*H:=by
   have A4x:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H))=
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*(i:ℤ)+10134+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uf7];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=10134+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1830:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=>318)):ℤ)=
   (n:ℤ)*(∑ i:Fin 318,((ugH 1830 10134 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=>318) (fun _=>3)):ℤ)=
   (n:ℤ)*(∑ i:Fin 318,((ugN 1830 10134 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*(i:ℤ)+10134+5*i+1))=7604604618:=by
 decide+kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=>318)):ℤ) -
   Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=>318) (fun _=>1))<=
   n*(683064*((T:ℤ)+1)+7604604618*H):=by
 have single:
   (∑ i:Fin 318,(((ugH 1830 10134 T H i.val).card:ℤ)-(ugN 1830 10134 T H 1 i.val).card))<=
    683064*((T:ℤ)+1)+7604604618*H:=by
  have ACa:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H))=
    683064*((T:ℤ)+1)+7604604618*H:=by
   have A4x:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H))=
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1))+
     (H:ℤ)*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*(i:ℤ)+10134+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[A4x,ufr,uza];ring
  rw[<-ACa,<-Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[BMC,BMC]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=10134+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1830:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=>318)):ℤ)=
   (n:ℤ)*(∑ i:Fin 318,((ugH 1830 10134 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=>318) (fun _=>1)):ℤ)=
   (n:ℤ)*(∑ i:Fin 318,((ugN 1830 10134 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<-mul_sub,<-Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem Bcj (LG AyX Ata T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Ayx LG AyX Ata) 1830 10134 T H (fun _=>318)):ℤ) -
   Fintype.card (ud7 (Ayx LG AyX Ata) 1830 10134 T H (fun _=>318) ui7)<=
   LG*(2049192*((T:ℤ)+1)+7831854944*H)+
   AyX*(683064*((T:ℤ)+1)+7604604618*H)+
   Ata*(683064*((T:ℤ)+1)+7604604618*H):=by
 have a:=uzZ LG T H ht
 have b:=usb AyX T H ht
 have c:=usb Ata T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Ayx,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def AA7 (n₀ LG Lc E f:ℤ):ℤ:=
 11679092079-1640*(n₀+LG+E)-68*Lc+636*f
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=876282481*q
 (W+1)*((T+1)*15202303-q*77026270221-h*1022252335) -
  (T+1)*80767807390676910+q*505304901919884445570+h*9882189317635527635 -
  MW*((T+1)*1022252335-q*9424400467825-h*935617077985)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=876282481*q
 (W-WF+2)*((T-H+1)*15186680-q*76909145685-h*1020577885) -
  (T-H+1)*80644993552225190+q*504289285469161592670+h*9861186599839682825 -
  MW*((T-H+1)*1020577885-q*9404370693265-h*933574247765)
def CLm (q H:ℕ) (n₀ LG Lc nReg f Ts:ℤ):ℤ:=
 let T:ℕ:=876282481*q
 let c:=AMd q T H 2790 2
 let a:=AMd q T H 2790 1
 2097152*c+n₀*(AMd q T H 2790 0-c)+LG*(a-c)+
  Lc*(AMd q T H 3576 3-c)+nReg*(AMd q T H 3610 2-c)+
  f*(AMd q T H 3108 1-a)+
  nReg*3061880*((T:ℤ)+1830*H+1)+f*(2049192*((T:ℤ)+1)+7831854944*H)-Ts*(1366128*((T:ℤ)+1))
def ACW (q H h:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E f
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*CLm q H n₀ LG Lc (2097152-n₀-LG-Lc-E) f Ts
def AVA (q:ℕ) (t n₀ LG Lc E f Ts MW:ℤ):Prop:=
 (1048575*(8304+1830)+1830*MW<=AA7 n₀ LG Lc E f)/\
 (1048575*(8304+1830-5)+1829*MW<=AA7 n₀ LG Lc E f-(t+5242874))/\
 0<ACW q (5*q) 0 t n₀ LG Lc E f Ts MW/\
 0<ACW q (42*q) 0 t n₀ LG Lc E f Ts MW/\
 0<ACW q (42*q) (37*q) t n₀ LG Lc E f Ts MW
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<=H) (hi:H<=42*q) (AAq:h+5*q<=H)
  (t n₀ LG Lc E f Ts MW:ℤ) (positive:AVA q t n₀ LG Lc E f Ts MW):
  0<ACW q H h t n₀ LG Lc E f Ts MW:=by
 obtain ⟨_,_,p₀,AlY,A9Z⟩:=positive
 have eq:37*(q:ℤ)*ACW q H h t n₀ LG Lc E f Ts MW=
   (42*(q:ℤ)-H)*ACW q (5*q) 0 t n₀ LG Lc E f Ts MW+
   ((H:ℤ)-5*q-h)*ACW q (42*q) 0 t n₀ LG Lc E f Ts MW+
   h*ACW q (42*q) (37*q) t n₀ LG Lc E f Ts MW:=by
  unfold ACW AgX AgV CLm AMd
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p₀;have bp:=mul_nonneg b AlY.le;have cp:=mul_nonneg c A9Z.le;omega
 .have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e AlY;have cp:=mul_nonneg c A9Z.le;omega
 .have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b AlY.le;have cp:=mul_pos e A9Z;omega
def Aek {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (MW:ℕ) (marks:Bool:=true):Prop:=
 AVA q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (VF f) (uhD f).card (uh6 f).card MW
private theorem uf1 (r n₀ LG Lc E f:ℕ) (part:n₀+LG+Lc+r+E=2097152):
  (AWV r Lc f:ℤ)=AA7 n₀ LG Lc E f:=by
 have nz:1<=2*(base*ACO+(AJv*r+Au4*Lc)+AiA*f):=
  (by decide:1<=2*(base*ACO)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold AWV AA7
 push_cast [Nat.cast_sub nz]
 norm_num[base,ACO,AJv,Au4,AiA]
 lia
private theorem uzg (q W WF MW:ℕ) (n₀ LG Lc E f Ts:ℤ)
  (w:(W:ℤ)=AA7 n₀ LG Lc E f)
  (pass:AVA q ((WF:ℤ)-5242874) n₀ LG Lc E f Ts MW):
  1048575*(8304+1830)+1830*MW<=W/\1048575*(8300+1829)+1829*MW<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<-w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem FEv (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(8304+1830)+h*1830<=AZz q+1/\q*(8304+1830-5)+h*1829<=AZz q-H+1/\H<=AZz q:=by
 rcases hq with rfl | rfl<;>simp only[AZz]<;>omega
private theorem upv (q h W MW:ℕ):
  AhM 1048575 W 1830 q (AZz q) 8304 MW h 1=AgX q h W MW:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[AgX,AZz]
private theorem upn (q H h W WF MW:ℕ) (hWF:WF<=W) (hH:H<=AZz q):
  AhM 1048575 (W-WF) 1829 q (AZz q-H) 8300 MW h 2=
   AgV q H h W WF MW:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[AgV,AZz,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  (Kw:∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+VF f=2097152:=by
 have Ctr:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,RI⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,RI.1⟩
 have part:=ucg.Cib (Finset.univ:Finset I) f.k Kw (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold VF
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ LG Lc nReg E f Ts MW:ℤ) (part:n₀+LG+Lc+nReg+E=2097152)
  (ww:W=AA7 n₀ LG Lc E f) (tw:WF=t+5242874):
  AgX q h W MW-AgV q H h W WF MW-2*CLm q H n₀ LG Lc nReg f Ts=
   ACW q H h t n₀ LG Lc E f Ts MW:=by
 unfold ACW
 have rr:nReg=2097152-n₀-LG-Lc-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  Qc 2788 1829=10579626774/\Sv 2788 1829=26901786109487:=
 ubt.O3 (by decide+kernel)
private theorem umn:
  Qc 2789 1829=10588158190/\Sv 2789 1829=26930239186410:=
 ubt.O3 (by decide+kernel)
private theorem Dza:
  Qc 2790 1829=10596693265/\Sv 2790 1829=26958712673235:=
 ubt.O3 (by decide+kernel)
private theorem CiK:
  Qc 2790 1830=10601047990/\Sv 2790 1830=26974215943735:=
 ubt.O3 (by decide+kernel)
private theorem usM:
  Qc 3608 1829=18804043504/\Sv 3608 1829=57756777038247:=
 ubt.O3 (by decide+kernel)
private theorem Dzq:
  Qc 3610 1830=18835213700/\Sv 3610 1830=57884486729695:=
 ubt.O3 (by decide+kernel)
private theorem usO:
  Qc 3576 1830=18444878791/\Sv 3576 1830=56277502168155:=
 ubt.O3 (by decide+kernel)
private theorem usN:
  Qc 3573 1829=18402735814/\Sv 3573 1829=56105731122042:=
 ubt.O3 (by decide+kernel)
private theorem umq:
  Qc 3108 1830=13502083921/\Sv 3108 1830=37109124509283:=
 ubt.O3 (by decide+kernel)
private theorem usL:
  Qc 3106 1829=13477041639/\Sv 3106 1829=37017436972395:=
 ubt.O3 (by decide+kernel)
private theorem umr:
  Qc 3107 1829=13486736617/\Sv 3107 1829=37052749247308:=
 ubt.O3 (by decide+kernel)
attribute [local irreducible] Qc Sv in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=AZz q
  AMd q T H 3108 2-AMd q T H 2790 2+
   (683064*((T:ℤ)+1)+7604604618*H)<=
  AMd q T H 3108 1-AMd q T H 2790 1+
   (2049192*((T:ℤ)+1)+7831854944*H):=by
 rcases hq with rfl | rfl<;>
  norm_num[AZz,AMd,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,CiK.1,CiK.2,
   umr.1,umr.2]<;>omega
theorem uzX {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (ACs:5242874<=f.WF) (height:UT q f.F<=42*q)
  (Kw:∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:Aek f d.natDegree marks):AYk f d marks:=by
 let H:=UT q f.F
 let h:=AND d
 let T:=AZz q
 let MW:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let LG:=count f.k 1
 let Lc:=count f.k 3
 let nR:=(regular f).card
 let Ata:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=VF f
 let wt:=W f marks
 have part:n₀+LG+Lc+nR+nE=2097152:=uzH Kw
 have EXg:(n₀:ℤ)+LG+Lc+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=AA7 n₀ LG Lc nE nF:=
  uf1 nR n₀ LG Lc nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF MW n₀ LG Lc nE nF Ata weight pass
 have AAq:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=FEv q H h hq Hhi AAq
 have src:=(ufl 1048575 wt 1830 q T 8304 MW h (by decide) (by simpa only [Nat.mul_comm MW] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 1829 q (T-H) 8300 MW h (by decide) (by simpa only [Nat.mul_comm MW] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi Kw
 have ex:=Bcj (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.ATL 3610 1830 820 8304 (T+1830*H)):ℤ)
   =3061880*((T:ℤ)+1830*H+1):=by
  rw[ubo.CRD 3610 1830 820 8304 _ (by decide) (by decide)]
  norm_num[uf4.Epj,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi AAq t n₀ LG Lc nE nF Ata MW pass
 rw[<-uzd (wt:ℤ) f.WF q H h t n₀ LG Lc nR nE nF Ata MW EXg weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[Asi,CiJ,show wY=1048575 from rfl,
  show 1830-1=1829 by decide,show 8304-4=8300 by decide,
  show 8304+1830=10134 by decide,Nat.cast_add,Nat.cast_mul]
 unfold CLm at positive
 unfold CiE at p
 dsimp only[T,H,h,MW,n₀,LG,Lc,nR,nF,Ata,nE,wt,AZz] at src cof p ex rr positive ⊢
 have CiM:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,AZz] at CiM
 rw[HCo,Nat.cast_add] at positive
 rw[rr]
 rw[HC0,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (UT q f.F))
 linarith only[src,cof,p,ex,positive,CiM,hn]
def uos (q:ℕ) (A0z:Fin 3) (t n₀ LG Lc E f Ts MW:ℤ):ℤ:=
 ACW q (![5*q,42*q,42*q] A0z) (![0,0,37*q] A0z) t n₀ LG Lc E f Ts MW
attribute [local irreducible] Qc Sv in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (A0z:Fin 3)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Clj:0<=MW)
  (hf:0<=f) (hr:0<=Ts) (A01:uos q A0z t n₀ LG Lc E f Ts MW<=0):
  -1135207790215+4000000*t+8990288*n₀+4494194*LG-4447079*Lc+28*E+242890*f+719649*Ts-441041*MW<=0:=by
 rcases hq with rfl | rfl<;>fin_cases A0z<;>
  norm_num[ACW,AgX,AgV,AA7,CLm,AMd,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,Dza.1,Dza.2,
   CiK.1,CiK.2,usM.1,usM.2,Dzq.1,Dzq.2,
   usO.1,usO.2,usN.1,usN.2] at A01<;>
  linarith only[A01,Sf,TI,hn3,hE,Clj,hf,hr]
private theorem DFC (q:ℕ) (hq:q=1\/q=2) (A0z:Fin 3)
  {t n₀ LG Lc E f Ts MW:ℤ} (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E)
  (Clj:0<=MW) (hf:0<=f) (hr:0<=Ts)
  (EIB:MW<=428676) (Clc:f<=45000)
  (EsK:n₀+LG<=265701) (GX6:E+3*Lc<=289413)
  (hh:4330437*262144+10000000+441041*MW<=4000000*t+8990289*n₀+4494195*LG-4447079*Lc+242886*f+719648*Ts-0*E):0<uos q A0z t n₀ LG Lc E f Ts MW:=by
 by_contra! KG
 have hc:=ux3 q hq A0z Sf TI hn3 hE Clj hf hr KG
 linarith only[hc,hh,Clj,hf,hr,hE,Sf,TI,hn3,EIB,Clc,EsK,GX6]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ LG Lc E f Ts MW:ℤ}
  (ht0:0<=t) (CI7:t<=428676)
  (Sf:0<=n₀) (TI:0<=LG) (hn3:0<=Lc) (hE:0<=E) (Bmi:0<=MW)
  (h01:t+2*(n₀+LG)<=531402) (FRc:E+Lc<=289413) (Bjp:MW<=t)
  (hf:0<=f) (hr:0<=Ts) (BDv:Ts<=f)
  (Dbv:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (BzH:E+3*Lc<=289413)
  (DAY:1000*t+1278*(2*n₀+LG)<=317876000+1210*Lc) (Clc:f<=45000) (Ie4:Ts<=LG)
  (CRw:4330437*262144+10000000+441041*MW<=4000000*t+8990289*n₀+4494195*LG-4447079*Lc+242886*f+719648*Ts-0*E):
  AVA q t n₀ LG Lc E f Ts MW:=by
 unfold AVA
 refine ⟨?_,?_,?_⟩
 .unfold AA7;linarith only[Bjp,BDv,BzH,DAY,Ie4,CRw,Sf,hn3]
 .unfold AA7;linarith only[Bjp,BDv,BzH,DAY,Ie4,CRw,Sf,hn3]
 .have sx:n₀+LG<=265701:=by clear * - ht0 h01;omega
  exact ⟨DFC q hq 0 Sf TI hn3 hE Bmi hf hr (Bjp.trans CI7) Clc sx BzH CRw,
   DFC q hq 1 Sf TI hn3 hE Bmi hf hr (Bjp.trans CI7) Clc sx BzH CRw,
   DFC q hq 2 Sf TI hn3 hE Bmi hf hr (Bjp.trans CI7) Clc sx BzH CRw⟩
private theorem uzL {Kc Kl:I->K} {q:ℕ} (_f:Model Kc Kl q):
  2097152*(42*q)+BYl q<=
   5940000000000000000*q-500000000*q-ASq q-ASp q:=by
 unfold ASq ASp
 simp only[BYl]
 omega
private theorem uxt {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.AsL)
theorem uzB {Kc Kl:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
  (height:UT q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (Kw:∀ i,f.k i<=3) (ev:VF f+3*(three f).card<=289413)
  (BIY:count f.k 1<=262535)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (AN3:AYk f den marks):
  AFe Kc Kl q S P Az
   (5940000000000000000*q-500000000*q-ASq q-ASp q):=by
 have many:∀ z∈S,ACO<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:ACO<=ubx.A).trans (d.ARs ▸ d.D.A5a)
 let H:=UT q f.F
 have hT:H<=AZz q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans ACs
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  Asi CiJ (AZz q) H (by decide) hT (by decide) le_rfl wf AN3
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':Vi Q' wY<=CLl:=ufw ALl comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=Bci q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.Azg
  have onF:ABm (ZG f.F z) (P z)=0:=by
   rw[<-d.message,<-d.AV0]
   unfold ubY.Mt.F
   exact d.D.A1m
  have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
   rw[ubx.udz,<-d.ARs,d.BR9,d.message,d.Atw]
  exact root' z he (P z) (Az z) pd onF SP (CxD (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (Vi Q' wY:ℤ) -
    (∑ i∈Az z,(YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=CL3:=by
  obtain ⟨d⟩:=native z hz
  have ch:VJ f.WF f.k (Az z)=(f.WF:ℤ)-1048574 -∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d Kw
  have ACC:three f ⊆ Az z:=upI d
  have eq:(uhD f).card<=(Az z ∩ uhD f).card+45000:=by omega
  have D7J:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (O1 z hz) ch
   (Dzr (marks:=marks) ACC Kw
    (fun i=>YJ Q' (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) order')
  have hA:(ACO:ℤ)<=(ubx.A:ℤ):=by decide
  have ATm:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[D7J,hA,ATm]
 have AOE:AaN Kc Kl q (S \ E') P Az (BYl q):=
  AaN.lineOrder Q' base DzT (Bci q) CLl CL3 (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=>S \ E',fun _=>BYl q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases zz:z∈E'
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADO
end
end ProofsBetaMarkedPayer70
