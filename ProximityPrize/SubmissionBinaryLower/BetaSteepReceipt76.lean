import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsBetaLocal9bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay9b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:A+4*R<=W-4):
 wzl W n0 n1 v den E i m:=by
 rcases (show l=1\/l=2 by omega) with h₁|h₂
 ·exact FBA b invoice level h₁ infty
 exact Fzl b invoice level h₂ infty
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal9bStep63
section ProofsBetaLocal2Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 3000000
theorem uChU {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l j:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),FnA p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=1\/h=2) (jl:l=5):
 Rate.paid ulU 3997610 W n0 n1 v den E i m:=by
 subst l
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 rcases level with rfl|rfl
 ·have data:=invoice _ _ (uBYh (j:=j) trivial)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 rcases (show j=0\/j=1\/2<=j by omega) with sj|sj|sj
 ·have data:=invoice _ _ (uBYX sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 ·have data:=invoice _ _ (uBYi sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 ·have data:=invoice _ _ (uBYg sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal2Step63
section ProofsBetaUniform69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
section SteepReceipt76
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def wmb (k:ℕ) (a H ρ τ y:ℤ):Prop:=
  8<=τ->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
  let j:=min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))-1
  4*j<=8*a+20*ρ-8*τ+12*y/\(1<=j->8<=8*a+20*ρ-8*τ+12*y)
private theorem zzx {k:ℕ} {a H ρ τ y D B:ℤ} (de:D=8*a+20*ρ-8*τ)
 (ht:8<=τ) (g:wmb k a H ρ τ y)
 (hb:B=if D+12*y<8 then 4 else D+12*y+4):
 4*a<=B\/3*a<=D+20*y-32*τ\/32*τ<=2*a+D+10*y-10*H\/
   12*a<=32*τ+4*D+40+5*B:=by
 by_cases h₁:a<4*(2*τ-ρ-y)
 ·by_cases h₂:a-H-y<2*(2*τ-ρ-y)
  ·by_cases h₃:D+12*y<4*a
   ·have z:0<=(if k=4 then 0 else ubQ.ufX k):=by unfold ubQ.ufX;split_ifs<;>decide
    have h:=g ht h₁ h₂ (de ▸ h₃)
    rw[<-de] at h
    have hh:4*min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))<=B:=by
     rcases h with ⟨lo,hi⟩
     split_ifs at hb<;>omega
    clear*-z hh de
    by_cases hg:a<=-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k)
    ·rw[min_eq_left hg] at hh;omega
    ·rw[min_eq_right (by omega)] at hh;omega
   ·split_ifs at hb<;>omega
  ·omega
 ·omega
private theorem ww6 {k:ℕ} {a H ρ τ y t D ex:ℤ}
 (big:64<=τ) (htmod:(64:ℤ)∣τ) (ha:0<=a) (y1:0<=y/\y<=1) (lo:4<=D)
 (de:D=8*a+20*ρ-8*τ) (tt:2*t=a+H+y)
 (az:(a+y+ρ-2*τ)%2=0) (sz:t%2=0) (rz:(a+y+ρ-2*τ+t)%4=0)
 (uz:(a+y+ρ-2*τ+3*t)%8=0) (hp:0<=ex)
 (pol:a<=D\/4*a<=D+4*H+16) (mh:-1<=H) (slope:wmb k a H ρ τ y)
 (cc:a<=D\/4*a<=D+12*y\/4*a<=2*H+D+14*y+4\/
   (14*a<=10*H+3*D+40*y+20-16*τ/\4*a<=3*D+24*τ+45)\/(492<=D/\2*a<=5*D+100)):
  771437*(a%2)+39378<=513155*D+143876*H-249116*a+424479*y+10000*ex:=by
 let B:ℤ:=if D+12*y<8 then 4 else D+12*y+4
 have cut:=zzx de (by omega) slope (rfl:B=(if D+12*y<8 then 4 else D+12*y+4))
 clear slope
 dsimp[B] at cut
 split_ifs at cut<;>rcases cut with h|h|h|h<;>rcases cc with b|b|b|b|b<;>omega
private theorem zPv {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:wmi a H ρ τ) (slope:wmb 0 a H ρ τ y):
 771437*(a%2)<=513155*(8*a+20*ρ-8*τ)+143876*H-249116*a+424479*y+7322290+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have uz:=f.uz (by clear*-jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear*-ha tt hn mn mh d pol hrz az sz hru
   omega
 have big:64<=τ:=by clear*-dv ht zero;omega
 rw[ite_eq_left (by clear*-big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-pol hy;omega
 have cc:=wv4 s (by clear*-jl;omega) (by clear*-dv big;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol' pole (by omega)
 by_cases good:4<=8*a+20*ρ-8*τ
 · have h:=ww6 (ex:=0) big dv ha (by omega) good rfl tt az sz hrz hru (by decide) pol' (by omega) slope cc
   clear*-h hn mn;omega
 have guard:=zzx (D:=8*a+20*ρ-8*τ)
   (B:=if 8*a+20*ρ-8*τ+12*y<8 then 4 else 8*a+20*ρ-8*τ+12*y+4)
   rfl (by omega) slope rfl
 clear*-big mh d cc hy pol' ha hn mn good guard
 split_ifs at guard<;>rcases guard with h|h|h|h <;>
   rcases cc with c|c|c|c|c<;>omega
private theorem zNJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:wmi a H ρ τ) (slope:wmb 2 a H ρ τ y):
 771437*(a%2)+(if 1<=a then 39378 else 0)<=513155*(8*a+20*ρ-8*τ)+143876*H-249116*a+424479*y+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;(first | lia | omega))
 have az:=f.az (by clear*-jl;(first | lia | omega))
 have sz:=f.sz (by clear*-jl;(first | lia | omega))
 have rz:=f.rz (by clear*-jl;(first | lia | omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first | lia | omega)
 have uz:=f.uz (by clear*-jl;(first | lia | omega))
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;(first | lia | omega)
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>(pos e).2 rfl
   clear*-ha tt hn mn mh d pol hrz az sz hru z0
   (first | lia | omega)
 have big:64<=τ:=by clear*-dv ht zero;(first | lia | omega)
 rw[ite_eq_left (by clear*-big;(first | lia | omega):0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-pol hy;(first | lia | omega)
 have cc:=wv4 s (by clear*-jl;(first | lia | omega)) (by clear*-dv big;(first | lia | omega)) rfl (by clear*-hy;(first | lia | omega)) (by clear*-hy;(first | lia | omega)) pol' pole (by (first | lia | omega))
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by (first | lia | omega))
   have pay:1<=a->1<= i:=fun aa=>s.two rfl aa (by (first | lia | omega)) (by (first | lia | omega))
   have hard68:=s.hard (by clear*-jl;(first | lia | omega)) (by clear*-big;(first | lia | omega)) (Or.inr ⟨rfl,de⟩)
   have tiny68:2*a<=τ:=by
    by_contra! large
    have biga:2<=a:=by clear*-big large;(first | lia | omega)
    have high:3<=t:=by clear*-hH tt hy biga;(first | lia | omega)
    have q:3<=t+wd1 (a+y+ρ-2*τ) t:=by
     unfold wd1
     clear*-large big de hy hH tt
     (first | lia | omega)
    rcases hard68.plus (by (first | lia | omega)) biga high q with lo|⟨k,_⟩<;>(first | lia | omega)
   have hill:2*a<=H+9:=by
    clear*-cc hH de hy tiny68 big
    rcases cc with c|c|c|c|c<;>(first | lia | omega)
   have odd68:a%2=1:=by clear*-az de hy dv;(first | lia | omega)
   have pos68:=pay (by clear*-odd68 ha;(first | lia | omega))
   have more68:=hard68.more (by (first | lia | omega))
   unfold wpj wd1 at more68
   have tip68:=hard68.tip (by (first | lia | omega))
   have avoid68:5<=a-> 3*a>=2*t+3-> a+y+ρ-2*τ<= -5-> False:=by
    intro hh1 hh2 hh3
    rcases tip68 hh1 hh2 hh3 with q|⟨q,_⟩<;>clear*-q hh1<;>(first | lia | omega)
   have pattern64:(τ-a-5)%10=0:=by clear*-az de hy dv;(first | lia | omega)
   clear*-ha hn mn tt de dv big hy hH hru az sz hill odd68 pos68 pattern64 more68 avoid68
   by_contra! no
   have u5Z:a<=39:=by
    clear*-no mn big hill pos68 odd68 de hy
    (first | lia | omega)
   have d8:(8:ℤ)∣3*a+5-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t,?_⟩
    clear*-hu de hy
    (first | lia | omega)
   obtain ⟨r,dr⟩:=d8
   rw [ite_eq_left (show 1<=a by clear*-ha odd68;(first | lia | omega))] at no
   have listR:r=1\/r=2\/r=3\/r=4\/r=5\/r=6\/r=7\/r=8:=by
    clear*-ha odd68 pos68 hill no mn tt de big hy hH dr u5Z sz
    (first | lia | omega)
   have pair:(a=7/\t=10)\/(a=11/\t=14)\/(a=17/\t=24)\/(a=21/\t=28)\/(a=3/\t=6)\/(a=27/\t=38):=by
    clear*-ha odd68 pos68 hill no mn tt de big hy hH dr u5Z listR sz
    rcases listR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>(first | lia | omega)
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear*-more68 de dv big hy
     (first | lia | omega)
   · exact avoid68 (by decide) (by decide) (by clear*-de big hy;(first | lia | omega))
   · exact avoid68 (by decide) (by decide) (by clear*-de big hy;(first | lia | omega))
   · exact avoid68 (by decide) (by decide) (by clear*-de big hy;(first | lia | omega))
   · have bound:τ<=127:=by clear*-no mn pos68 tt de hy;(first | lia | omega)
     have choice:τ=64:=by clear*-bound dv big;(first | lia | omega)
     clear*-choice pattern64
     rcases choice with rfl<;>(first | lia | omega)
   · exact avoid68 (by decide) (by decide) (by clear*-de big hy;(first | lia | omega))
 have good:4<=8*a+20*ρ-8*τ:=by clear*-de d;(first | lia | omega)
 have h:=ww6 (ex:=0) big dv ha (by (first | lia | omega)) good rfl tt az sz hrz hru (by decide) pol' (by (first | lia | omega)) slope cc
 clear*-h hn mn;(first | lia | omega)
private theorem zRm {l:ℕ} {h a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (level:64∣h) (hpos:0<h) (h5:¬(5:ℤ)∣h) (dvh:h∣τ) (jl:l=4) (pole:wmi a H ρ τ) (slope:wmb 1 a H ρ τ y):
 771437*(a%2)<=513155*(8*a+20*ρ-8*τ)+143876*H-249116*a+424479*y+10000*ucQ h τ+3640208+155522*i+942187*m:=by
 have dv:64∣τ:=level.trans dvh
 have hq0:0<=ucQ h τ:=by have ht:=s.ht;unfold ucQ;split_ifs<;>(first | lia | omega)
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;(first | lia | omega))
 have az:=f.az (by clear*-jl;(first | lia | omega))
 have sz:=f.sz (by clear*-jl;(first | lia | omega))
 have rz:=f.rz (by clear*-jl;(first | lia | omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first | lia | omega)
 have uz:=f.uz (by clear*-jl;(first | lia | omega))
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;(first | lia | omega)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;(first | lia | omega)
   have first0:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun eq=>(first eq).1 rfl
   have dk:8*a+20*ρ-8*0= -4\/0<=8*a+20*ρ-8*0:=by clear*-ex d;(first | lia | omega)
   clear*-ha hn mn mh pol dk first0 tt hru sz az hq0
   rcases dk with dk|dk
   · have alt:a<=2\/a=7:=by clear*-ha pol dk;(first | lia | omega)
     rcases alt with alt|rfl<;>(first | lia | omega)
   ·(first | lia | omega)
 have big:64<=τ:=by clear*-dv ht zero;(first | lia | omega)
 rw[ite_eq_left (by clear*-big;(first | lia | omega):0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-pol hy;(first | lia | omega)
 have cc:=wv4 s (by clear*-jl;(first | lia | omega)) (by clear*-dv big;(first | lia | omega)) rfl (by clear*-hy;(first | lia | omega)) (by clear*-hy;(first | lia | omega)) pol' pole (by (first | lia | omega))
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2<=a->1<= i:=fun aa=>s.one rfl aa (by (first | lia | omega)) (by (first | lia | omega))
   have steps:=s.wj0 (by clear*-jl;(first | lia | omega)) (by clear*-big;(first | lia | omega))
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;(first | lia | omega)) (by clear*-de aa big hy;(first | lia | omega)) (by clear*-de aa big hy mh pol;(first | lia | omega))
      (by clear*-de aa hy;(first | lia | omega)) (by clear*-de hy;(first | lia | omega)) _ th n
    unfold ufA
    clear*-de aa th big hy
    (first | lia | omega)
   have stopB:2<=a->3<=t->t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear*-jl;(first | lia | omega)) (by clear*-de aa big hy;(first | lia | omega)) (by clear*-de aa big hy mh pol;(first | lia | omega))
      (by clear*-de aa hy;(first | lia | omega)) (by clear*-de hy;(first | lia | omega)) _ th n
    unfold ufA
    clear*-de aa th big hy
    (first | lia | omega)
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by clear*-jl;(first | lia | omega)) (by clear*-de aa big hy;(first | lia | omega)) (by clear*-de aa big hy mh pol;(first | lia | omega)) (by clear*-de aa hy;(first | lia | omega))
    rw[de,hy] at b
    rw[hy];clear*-b;(first | lia | omega)
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear*-aa hH tt hy;(first | lia | omega))
    clear*-de aa b big hy st tt hH
    (first | lia | omega)
   have hard:=s.hard (by clear*-jl;(first | lia | omega)) (by clear*-big;(first | lia | omega)) (Or.inl ⟨rfl,de⟩)
   have grade:5<=a->3*a>=2*t+3->a+y+ρ-2*τ<= -5->1<=m:=by
    intro hi he ht'
    rcases hard.tip (by (first | lia | omega)) hi he ht' with le|⟨_,b⟩
    ·clear*-le hi;(first | lia | omega)
    exact b
   have odd:=hard.odd (by (first | lia | omega))
   simp only [wd1] at odd
   have more:=hard.more (by (first | lia | omega))
   simp only [wpj,wd1] at more
   have small:2*a<=τ:=by clear*-de ha hH big tt hy stop;(first | lia | omega)
   have residue:(τ-a-1)%10=0:=by clear*-de az hy dv;(first | lia | omega)
   have compact64:4*a<=τ+4:=by clear*-ha hH mh big de hy tt stopB;(first | lia | omega)
   have pattern64:(τ-a-1)%10=0:=by clear*-az hy de dv;(first | lia | omega)
   clear*-ha hn mn tt mh de dv dvh hpos h5 level hq0 big hy hH hru stopB tip more pay compact64 pattern64 odd az sz hrz grade
   by_contra! no
   have u5Z:a<=35:=by
    clear*-ha hn mn mh de big hy hH no tip tt pay compact64 dv hq0
    by_contra! high
    have h128:128<=τ:=by clear*-high dv compact64;(first | lia | omega)
    have px:=pay (by (first | lia | omega))
    have tx:=tip (by (first | lia | omega))
    clear*-high px tx tt hy de no mn h128 hq0
    (first | lia | omega)
   have d8:(8:ℤ)∣3*a+3-t:=by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t,?_⟩
    clear*-hu de hy
    (first | lia | omega)
   obtain ⟨r,dr⟩:=d8
   have odd69:a%2=1:=by clear*-dv pattern64;(first | lia | omega)
   have large:2<=a:=by clear*-no ha odd69 hn mn tt de big hy hH dr hq0;(first | lia | omega)
   have px:=pay large
   have tx:=tip large
   have listR:r=1\/r=2\/r=3\/r=4\/r=5\/r=6:=by
    clear*-ha odd69 px tx no mn tt de big hy hH dr u5Z hq0 sz
    (first | lia | omega)
   have pair:(a=3/\t=4)\/(a=9/\t=14)\/(a=13/\t=18)\/(a=5/\t=10)\/(a=19/\t=28)\/(a=29/\t=42):=by
    clear*-ha odd69 px tx no mn tt de big hy hH dr u5Z hq0 listR sz
    rcases listR with rfl|rfl|rfl|rfl|rfl|rfl<;>(first | lia | omega)
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · clear*-more de dv big hy
     (first | lia | omega)
   · have h5t:(5:ℤ)∣τ:=by clear*-pattern64;(first | lia | omega)
     have hne:τ≠h:=by intro heq;exact h5 (heq ▸ h5t)
     have hqbig:64<=ucQ h τ:=by
      rcases dvh with ⟨q,hq⟩
      rcases level with ⟨q0,hq0x⟩
      have h64:64<=h:=by clear*-hpos hq0x;(first | lia | omega)
      have hge2:2<=q:=by
       by_contra hlt
       have hle:q<=1:=by (first | lia | omega)
       rcases (show q<=0\/q=1 by (first | lia | omega)) with hq00|rfl
       · nlinarith
       · exact hne (by linarith)
      have hge:64<=τ-h:=by nlinarith
      unfold ucQ;split_ifs
      · exact big
      · (first | lia | omega)
      · exact le_trans hge (le_max_right _ _)
     clear*-no mn px tt de hy hqbig;(first | lia | omega)
   · have pm:=grade (by decide) (by decide) (by clear*-de big hy;(first | lia | omega))
     clear*-no pm px tt de big hy hq0
     (first | lia | omega)
   · have bound:τ<=127:=by clear*-no mn px tt de hy hq0;(first | lia | omega)
     have choice:τ=64:=by clear*-bound dv big;(first | lia | omega)
     clear*-choice pattern64
     rcases choice with rfl<;>(first | lia | omega)
   · have h5t:(5:ℤ)∣τ:=by clear*-pattern64;(first | lia | omega)
     have hne:τ≠h:=by intro heq;exact h5 (heq ▸ h5t)
     have hqbig:64<=ucQ h τ:=by
      rcases dvh with ⟨q,hq⟩
      rcases level with ⟨q0,hq0x⟩
      have h64:64<=h:=by clear*-hpos hq0x;(first | lia | omega)
      have hge2:2<=q:=by
       by_contra hlt
       have hle:q<=1:=by (first | lia | omega)
       rcases (show q<=0\/q=1 by (first | lia | omega)) with hq00|rfl
       · nlinarith
       · exact hne (by linarith)
      have hge:64<=τ-h:=by nlinarith
      unfold ucQ;split_ifs
      · exact big
      · (first | lia | omega)
      · exact le_trans hge (le_max_right _ _)
     clear*-no mn px tt de hy hqbig;(first | lia | omega)
   · have pm:=grade (by decide) (by decide) (by clear*-de big hy;(first | lia | omega))
     clear*-no pm px tt de big hy hq0
     (first | lia | omega)
 have ge12:-4<=8*a+20*ρ-8*τ:=by clear*-d de;(first | lia | omega)
 by_cases good:4<=8*a+20*ρ-8*τ
 · have h:=ww6 (ex:=0) big dv ha (by (first | lia | omega)) good rfl tt az sz hrz hru (by decide) pol' (by (first | lia | omega)) slope cc
   clear*-h hn mn hq0;(first | lia | omega)
 have guard:=zzx (D:=8*a+20*ρ-8*τ)
   (B:=if 8*a+20*ρ-8*τ+12*y<8 then 4 else 8*a+20*ρ-8*τ+12*y+4)
   rfl (by (first | lia | omega)) slope rfl
 clear*-big mh ge12 cc hy pol ha hn mn good hq0 guard
 split_ifs at guard<;>rcases guard with h|h|h|h <;>
   rcases cc with c|c|c|c|c<;>(first | lia | omega)
private theorem zNw {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:wmi a H ρ τ) (slope:wmb 3 a H ρ τ y):
 771437*(a%2)<=513155*(8*a+20*ρ-8*τ)+143876*H-249116*a+424479*y-3965147:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have uz:=f.uz (by clear*-jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear*-ha ht tt mh d sim hy
 omega
private theorem zNG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:wmi a H ρ τ) (slope:wmb 4 a H ρ τ y):
 771437*(a%2)<=513155*(8*a+20*ρ-8*τ)+143876*H-249116*a+424479*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;(first | lia | omega))
 have az:=f.az (by clear*-jl;(first | lia | omega))
 have sz:=f.sz (by clear*-jl;(first | lia | omega))
 have rz:=f.rz (by clear*-jl;(first | lia | omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first | lia | omega)
 have uz:=f.uz (by clear*-jl;(first | lia | omega))
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;(first | lia | omega)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>ext0 e rfl
   have pole:=pole.1
   unfold zx1 at pole
   have uhy:a<=8*a+20*ρ+20:=by clear*-pole;(first | lia | omega)
   clear*-ha tt mh yl yh d pol z0 uhy sz az hrz hru
   by_cases enough:8<=8*a+20*ρ
   ·clear*-ha mh yl yh pol uhy enough
    (first | lia | omega)
   have cases68:8*a+20*ρ=0\/8*a+20*ρ=4:=by clear*-d enough;(first | lia | omega)
   obtain hz|hz:=cases68
   ·have aa:a=0:=z0 (by (first | lia | omega))
    (first | lia | omega)
   ·have choices:a=3\/a=8\/a=13\/a=18\/a=23:=by clear*-ha hz uhy;(first | lia | omega)
    clear*-choices hz tt sz pol yl yh az hrz hru mh
    rcases choices with rfl|rfl|rfl|rfl|rfl<;>(first | lia | omega)
 have big:64<=τ:=by clear*-dv ht zero;(first | lia | omega)
 have hy:=yu (by (first | lia | omega))
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-pol hy;(first | lia | omega)
 have cc:=wv4 s (by clear*-jl;(first | lia | omega)) (by clear*-dv big;(first | lia | omega)) rfl (by clear*-hy;(first | lia | omega)) (by clear*-hy;(first | lia | omega)) pol' pole (by (first | lia | omega))
 by_cases de:8*a+20*ρ-8*τ=0
 · obtain ⟨hH,ho⟩:=pos (by (first | lia | omega)) de
   have tiny68:2*a<=τ:=by
    by_contra! large
    have steps:=s.wj0 (by clear*-jl;(first | lia | omega)) (by clear*-big;(first | lia | omega))
    have aa:3<=a:=by clear*-big large;(first | lia | omega)
    have th:3<=t:=by clear*-hH tt hy aa;(first | lia | omega)
    apply steps.stop3 (by clear*-jl;(first | lia | omega)) (by clear*-aa de big hy;(first | lia | omega))
      (by clear*-hH de big hy ha;(first | lia | omega)) (by (first | lia | omega)) (by (first | lia | omega)) _ th _
    ·unfold ufA
     clear*-de aa th big hy
     (first | lia | omega)
    ·unfold wd1
     clear*-de tt hH big large hy
     (first | lia | omega)
   have ji0:a=2->128<=τ:=by clear*-dv de big;(first | lia | omega)
   have edge71:a=2->H=2->256<=τ:=by clear*-dv de big tt hy hru;(first | lia | omega)
   have hne:3<=a->a≠H:=fun ha3 eq=>ext1 de eq (by (first | lia | omega)) (by (first | lia | omega)) (by (first | lia | omega)) ha3
   clear*-edge71 ji0 de hH ho cc hy big ha tiny68 tt hrz hru dv hne
   by_cases odd:a%2=1
   ·(first | lia | omega)
   rcases (show a=0\/a=2\/4<=a by clear*-ha odd;(first | lia | omega)) with h|h|h<;>(first | lia | omega)
 have good:4<=8*a+20*ρ-8*τ:=by clear*-de d;(first | lia | omega)
 have h:=ww6 (ex:=0) big dv ha (by (first | lia | omega)) good rfl tt az sz hrz hru (by decide) pol' (by (first | lia | omega)) slope cc
 clear*-h;(first | lia | omega)
def qCb (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m-> h∣τ->
  wmi a H ρ τ-> wmb k a H ρ τ y->
  r.den*(a%2)+r.pen k a<=p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
private theorem zR0 {h:ℤ} {l:ℕ} (level:64∣h) (hpos:0<h) (h5:¬(5:ℤ)∣h) (jl:l=4):
 qCb ⟨513155,143876,-249116,424479,0,10000,0⟩ uka h l:=by
 intro k a H ρ τ y t φ i m row dv pole slope
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=level.trans dv
 have hq0:0<=ucQ h τ:=by have ht:=row.ht;unfold ucQ;split_ifs<;>omega
 interval_cases k
 ·have c:=zPv row dw jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=zRm row level hpos h5 dv jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=zNJ row dw jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=zNw row dw jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=zNG row dw jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];omega
theorem ztV {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B) (gap:8*U+256<=S)
 (invoice:∀ (p:Mix) (r:Rate),qCb p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (hpos:0<h) (h5:¬(5:ℤ)∣h) (jl:l=4):
 Rate.paid uka 4105250 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (zR0 level hpos h5 jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,gap]
end SteepReceipt76
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
end ProofsBetaUniform69
