import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.BetaUniformSecond69
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
set_option Elab.async false
set_option linter.all false
section ProofsBetaLocal9bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay9b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:A+4*R<=W-4):
 paid74 W n0 n1 v den E i m:=by
 rcases (show l=1\/l=2 by omega) with h₁|h₂
 .exact pay9b1 b invoice level h₁ infty
 exact pay9b2 b invoice level h₂ infty
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal9bStep63
section ProofsBetaLocal2Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 3000000
theorem uChU {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l j:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uAC6 p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=1\/h=2) (jl:l=5):
 Rate.paid ulU 3997610 W n0 n1 v den E i m:=by
 subst l
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 rcases level with rfl|rfl
 .have data:=invoice _ _ (uBYh (j:=j) trivial)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 rcases (show j=0\/j=1\/2<=j by omega) with sj|sj|sj
 .have data:=invoice _ _ (uBYX sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 .have data:=invoice _ _ (uBYi sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 .have data:=invoice _ _ (uBYg sj)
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
def SlopeGuard (k:ℕ) (a H ρ τ y:ℤ):Prop:=
  8<=τ→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
  let j:=min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))-1
  4*j<=8*a+20*ρ-8*τ+12*y/\(1<=j->8<=8*a+20*ρ-8*τ+12*y)
private theorem slopeCases {k:ℕ} {a H ρ τ y D B:ℤ} (de:D=8*a+20*ρ-8*τ)
 (ht:8<=τ) (g:SlopeGuard k a H ρ τ y)
 (hb:B=if D+12*y<8 then 4 else D+12*y+4) :
 4*a<=B \/ 3*a<=D+20*y-32*τ \/ 32*τ<=2*a+D+10*y-10*H \/
   12*a<=32*τ+4*D+40+5*B:=by
 by_cases h₁:a<4*(2*τ-ρ-y)
 .by_cases h₂:a-H-y<2*(2*τ-ρ-y)
  .by_cases h₃:D+12*y<4*a
   .have z:0<=(if k=4 then 0 else ubQ.ufX k):=by unfold ubQ.ufX;split_ifs <;> decide
    have h:=g ht h₁ h₂ (de ▸ h₃)
    rw[<-de] at h
    have hh:4*min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))<=B:=by
     rcases h with ⟨lo,hi⟩
     split_ifs at hb <;> lia
    clear * - z hh de
    by_cases hg:a<=-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k)
    .rw[min_eq_left hg] at hh;lia
    .rw[min_eq_right (by lia)] at hh;lia
   .split_ifs at hb <;> lia
  .lia
 .lia
private theorem steepGoodSlope {k:ℕ} {a H ρ τ y t D ex:ℤ}
 (big:64<=τ) (htmod:(64:ℤ)∣τ) (ha:0<=a) (y1:0<=y/\y<=1) (lo:4<=D)
 (de:D=8*a+20*ρ-8*τ) (tt:2*t=a+H+y)
 (az:(a+y+ρ-2*τ)%2=0) (sz:t%2=0) (rz:(a+y+ρ-2*τ+t)%4=0)
 (uz:(a+y+ρ-2*τ+3*t)%8=0) (hp:0<=ex)
 (pol:a<=D\/4*a<=D+4*H+16) (mh:-1<=H) (slope:SlopeGuard k a H ρ τ y)
 (cc:a<=D \/ 4*a<=D+12*y \/ 4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ /\ 4*a<=3*D+24*τ+45) \/ (492<=D/\2*a<=5*D+100)):
  771437*(a%2)+39378<=513800*D+137426*H-247826*a+428000*y+10000*ex:=by
 let B:ℤ:=if D+12*y<8 then 4 else D+12*y+4
 have cut:=slopeCases de (by omega) slope (rfl:B=(if D+12*y<8 then 4 else D+12*y+4))
 clear slope az sz rz uz htmod tt
 dsimp[B] at cut
 split_ifs at cut <;> rcases cut with h|h|h|h <;> rcases cc with b|b|b|b|b <;> lia
private theorem uDzNNewUnified {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ) (slope:SlopeGuard 0 a H ρ τ y):
 771437*(a%2)<=513800*(8*a+20*ρ-8*τ)+137426*H-247826*a+428000*y+7322290+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy pol ⊢;subst y
   clear * - ha tt hn mn mh d pol hrz az sz hru
   lia
 have big:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by lia:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 . lia
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;lia
 have cc:=clip72 s (by omega) (by omega) rfl (by omega) (by omega) pol' pole (by omega)
 by_cases good:4<=8*a+20*ρ-8*τ
 . have h:=steepGoodSlope (ex:=0) big dv ha (by omega) good rfl tt az sz hrz hru (by decide) pol' (by omega) slope cc
   clear * - h hn mn;lia
 have guard:=slopeCases (D:=8*a+20*ρ-8*τ)
   (B:=if 8*a+20*ρ-8*τ+12*y<8 then 4 else 8*a+20*ρ-8*τ+12*y+4)
   rfl (by omega) slope rfl
 clear * - big mh d cc hy pol' ha hn mn good guard
 split_ifs at guard <;> rcases guard with h|h|h|h <;>
   rcases cc with c|c|c|c|c <;> lia
private theorem uDzPNewUnified {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ) (slope:SlopeGuard 2 a H ρ τ y):
 771437*(a%2)+(if 1<=a then 39378 else 0)<=513800*(8*a+20*ρ-8*τ)+137426*H-247826*a+428000*y+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by lia)
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by lia)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   lia
 have big:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by lia:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 . lia
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;lia
 have cc:=clip72 s (by lia) (by lia) rfl (by lia) (by lia) pol' pole (by lia)
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (by lia)
   have pay:1<=a->1<= i:=fun aa=>s.two rfl aa (by linarith only[hH,aa]) (by linarith only[big])
   have hard68:=s.hard (by lia) (by lia) (Or.inr ⟨rfl,de⟩)
   have tiny68:2*a<=τ:=by
    by_contra! large
    have biga:2<=a:=by clear * - big large;lia
    have high:3<=t:=by clear * - hH tt hy biga;lia
    have q:3<=t+root1 (a+y+ρ-2*τ) t:=by
     unfold root1
     clear * - large big de hy hH tt
     lia
    rcases hard68.plus (by lia) biga high q with lo|⟨k,_⟩ <;> lia
   have hill:2*a<=H+9:=by
    clear * - cc hH de hy tiny68 big
    rcases cc with c|c|c|c|c <;> lia
   have odd68:a%2=1:=by clear * - az de hy dv;lia
   have pos68:=pay (by clear * - odd68 ha;lia)
   have more68:=hard68.more (by lia)
   unfold root2 root1 at more68
   have tip68:=hard68.tip (by lia)
   have avoid68:5<=a -> 3*a>=2*t+3 -> a+y+ρ-2*τ<= -5 -> False:=by
    intro hh1 hh2 hh3
    rcases tip68 hh1 hh2 hh3 with q|⟨q,_⟩ <;> clear * - q hh1 <;> lia
   have pattern64:(τ-a-5)%10=0:=by clear * - az de hy dv;lia
   clear * - ha hn mn tt de dv big hy hH hru az sz hill odd68 pos68 pattern64 more68 avoid68 tiny68
   by_contra! no
   have u5Z:a<=39:=by
    by_contra! large
    apply avoid68 (by lia) _ (by clear * - de hy tiny68 big;lia)
    clear * - large no mn big pos68 odd68 de hy tt
    lia
   have nn:137426*H<247826*a+230814:=by clear * - no mn pos68 de hy;lia
   have d8 : (8:ℤ) ∣ 3*a+5-t := by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t, ?_⟩
    clear * - hu de hy
    lia
   obtain ⟨r,dr⟩:=d8
   rw [ite_eq_left (show 1<=a by clear * - ha odd68;lia)] at no
   have listR:r=1\/r=2\/r=3\/r=4\/r=5\/r=6\/r=7\/r=8:=by
    clear * - ha odd68 hill nn tt hy hH dr u5Z sz
    lia
   have pair:(a=7/\t=10)\/(a=11/\t=14)\/(a=17/\t=24)\/(a=21/\t=28)\/(a=3/\t=6)\/(a=27/\t=38)\/(a=37/\t=52):=by
    clear * - odd68 hill nn tt hy hH dr listR
    have av:a=7\/a=11\/a=17\/a=21\/a=3\/a=27\/a=37:=by rcases listR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lia
    rcases av with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> lia
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   . clear * - more68 de dv big hy
     lia
   . exact avoid68 (by decide) (by decide) (by clear * - de big hy;lia)
   . exact avoid68 (by decide) (by decide) (by clear * - de big hy;lia)
   . exact avoid68 (by decide) (by decide) (by clear * - de big hy;lia)
   . have bound:τ<=127:=by clear * - no mn pos68 tt de hy;lia
     have choice:τ=64:=by clear * - bound dv big;lia
     clear * - choice pattern64
     rcases choice with rfl <;> lia
   . exact avoid68 (by decide) (by decide) (by clear * - de big hy;lia)
   . exact avoid68 (by decide) (by decide) (by clear * - de big hy;lia)
 have good:4<=8*a+20*ρ-8*τ:=by clear * - de d;lia
 have h:=steepGoodSlope (ex:=0) big dv ha (by lia) good rfl tt az sz hrz hru (by decide) pol' (by lia) slope cc
 clear * - h hn mn;lia
private theorem uDzONewUnified {l:ℕ} {h a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (level:64∣h) (hpos:0<h) (h5:¬(5:ℤ)∣h) (dvh:h∣τ) (jl:l=4) (pole:Pole72 a H ρ τ) (slope:SlopeGuard 1 a H ρ τ y):
 771437*(a%2)<=513800*(8*a+20*ρ-8*τ)+137426*H-247826*a+428000*y+10000*ucQ h τ+3640208+155522*i+942187*m:=by
 have dv:64∣τ:=level.trans dvh
 have hq0:0<=ucQ h τ:=by have ht:=s.ht;unfold ucQ;split_ifs <;> lia
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by lia)
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by lia)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=fun hh=>lt_irrefl _ (pos hh).1
   have first0:8*a+20*ρ-8*0= -4→a=7->5<=H:=fun eq=> (first eq).1 rfl
   have dk:8*a+20*ρ-8*0= -4 \/ 0<=8*a+20*ρ-8*0:=by clear * - ex d;lia
   clear * - ha hn mn mh pol dk first0 tt hru sz az hq0
   rcases dk with dk|dk
   . have alt:a<=2 \/ a=7:=by clear * - ha pol dk;lia
     rcases alt with alt|rfl <;> lia
   .lia
 have big:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by lia:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 . lia
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;lia
 have cc:=clip72 s (by lia) (by lia) rfl (by lia) (by lia) pol' pole (by lia)
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have pay:2<=a->1<= i:=fun aa=>s.one rfl aa (by linarith only[hH,aa]) (by linarith only[big])
   have steps:=s.law64 (by lia) (by lia)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by lia) (by clear * - de aa big hy;lia) (by clear * - de aa big hy mh pol;lia)
      (by clear * - de aa hy;lia) (by clear * - de hy;lia) _ th n
    unfold ufA
    clear * - de aa th big hy
    lia
   have stopB:2<=a->3<=t→t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by lia) (by clear * - de aa big hy;lia) (by clear * - de aa big hy mh pol;lia)
      (by clear * - de aa hy;lia) (by clear * - de hy;lia) _ th n
    unfold ufA
    clear * - de aa th big hy
    lia
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by lia) (by clear * - de aa big hy;lia) (by clear * - de aa big hy mh pol;lia) (by clear * - de aa hy;lia)
    rw[de,hy] at b
    rw[hy];clear * - b;lia
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear * - aa hH tt hy;lia)
    clear * - de aa b big hy st tt hH
    omega
   have hard:=s.hard (by lia) (by lia) (Or.inl ⟨rfl,de⟩)
   have grade:5<=a->3*a>=2*t+3→a+y+ρ-2*τ<= -5->1<=m:=by
    intro hi he ht'
    rcases hard.tip (by lia) hi he ht' with le|⟨_,b⟩
    .clear * - le hi;lia
    exact b
   have odd:=hard.odd (by lia)
   simp only [root1] at odd
   have more:=hard.more (by lia)
   simp only [root2,root1] at more
   have compact64:4*a<=τ+4:=by clear * - ha hH mh big de hy tt stopB;lia
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;lia
   clear * - ha hn mn tt mh de dv dvh hpos h5 level hq0 big hy hH hru stopB tip more pay compact64 pattern64 odd az sz hrz grade
   by_contra! no
   have u5Z:a<=35:=by
    clear * - ha hn mn mh de big hy hH no tip tt pay compact64 dv hq0 grade pattern64
    by_contra! high
    have h128:128<=τ:=by clear * - high dv compact64;lia
    have px:=pay (by lia)
    have tx:=tip (by lia)
    by_cases low:3*a>=2*t+3
    .have pm:=grade (by lia) low (by clear * - compact64 de hy big;lia)
     clear * - high px tx tt hy de no pm h128 hq0
     lia
    have ae:a%2=1:=by clear * - dv pattern64;lia
    clear * - high px tx tt hy de no mn h128 hq0 low ae
    lia
   have d8 : (8:ℤ) ∣ 3*a+3-t := by
    obtain ⟨u,hu⟩:=Int.dvd_of_emod_eq_zero hru
    refine ⟨5*u+τ-2*t, ?_⟩
    clear * - hu de hy
    lia
   obtain ⟨r,dr⟩:=d8
   have odd69:a%2=1:=by clear * - dv pattern64;lia
   have large:2<=a:=by clear * - no ha odd69 hn mn tt de big hy hH dr hq0;lia
   have px:=pay large
   have tx:=tip large
   have nn:137426*H<247826*a+661000:=by clear * - no mn px hq0 de hy;lia
   have listR:r=1\/r=2\/r=3\/r=4\/r=5\/r=6:=by
    clear * - ha odd69 tx nn tt hy hH dr u5Z sz
    lia
   have pair:(a=3/\t=4)\/(a=9/\t=14)\/(a=13/\t=18)\/(a=5/\t=10)\/(a=19/\t=28)\/(a=29/\t=42):=by
    clear * - odd69 tx nn tt hy hH dr listR
    have av:a=3\/a=9\/a=13\/a=5\/a=19\/a=29:=by rcases listR with rfl|rfl|rfl|rfl|rfl|rfl <;> lia
    rcases av with rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> lia
   have hqb:(5:ℤ)∣τ->64<=ucQ h τ:=by
    intro h5t
    have hne:τ≠h:=by intro heq;exact h5 (heq ▸ h5t)
    rcases dvh with ⟨q,hq⟩
    rcases level with ⟨q0,hq0x⟩
    have h64:64<=h:=by clear * - hpos hq0x;lia
    have hge2:2<=q:=by
     by_contra hlt
     rcases (show q<=0 \/ q=1 by lia) with hq00|rfl
     . linarith only[mul_nonpos_of_nonneg_of_nonpos hpos.le hq00,hq,big]
     . exact hne (by linarith)
    have hge:64<=τ-h:=by linarith only[mul_le_mul_of_nonneg_left hge2 hpos.le,hq,h64]
    unfold ucQ;split_ifs
    . exact big
    . lia
    . exact le_trans hge (le_max_right _ _)
   rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   . clear * - more de dv big hy
     lia
   . have hqbig:=hqb (by clear * - pattern64;lia)
     clear * - no mn px tt de hy hqbig;lia
   . have pm:=grade (by decide) (by decide) (by clear * - de big hy;lia)
     clear * - no pm px tt de big hy hq0
     lia
   . have bound:τ<=127:=by clear * - no mn px tt de hy hq0;lia
     have choice:τ=64:=by clear * - bound dv big;lia
     clear * - choice pattern64
     rcases choice with rfl <;> lia
   . have hqbig:=hqb (by clear * - pattern64;lia)
     clear * - no mn px tt de hy hqbig;lia
   . have pm:=grade (by decide) (by decide) (by clear * - de big hy;lia)
     clear * - no pm px tt de big hy hq0
     lia
 have ge12:-4<=8*a+20*ρ-8*τ:=by clear * - d de;lia
 by_cases good:4<=8*a+20*ρ-8*τ
 . have h:=steepGoodSlope (ex:=0) big dv ha (by lia) good rfl tt az sz hrz hru (by decide) pol' (by lia) slope cc
   clear * - h hn mn hq0;lia
 have guard:=slopeCases (D:=8*a+20*ρ-8*τ)
   (B:=if 8*a+20*ρ-8*τ+12*y<8 then 4 else 8*a+20*ρ-8*τ+12*y+4)
   rfl (by lia) slope rfl
 clear * - big mh ge12 cc hy pol ha hn mn good hq0 guard
 split_ifs at guard <;> rcases guard with h|h|h|h <;>
   rcases cc with c|c|c|c|c <;> lia
private theorem uDzQNewUnified {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ) (slope:SlopeGuard 3 a H ρ τ y):
 771437*(a%2)<=513800*(8*a+20*ρ-8*τ)+137426*H-247826*a+428000*y-3965147:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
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
private theorem uDzRNewUnified {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (except:¬(a=10/\8*a+20*ρ-8*τ=0/\0<τ)) (jl:l=4) (pole:Pole72 a H ρ τ) (slope:SlopeGuard 4 a H ρ τ y):
 771437*(a%2)<=513800*(8*a+20*ρ-8*τ)+137426*H-247826*a+428000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by lia)
 have az:=f.az (by lia)
 have sz:=f.sz (by lia)
 have rz:=f.rz (by lia)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by lia)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 . subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>ext0 e rfl
   have pole:=pole.1
   unfold Pole65 at pole
   have uhy:a<=8*a+20*ρ+20:=by clear * - pole;lia
   clear * - ha tt mh yl yh d pol z0 uhy sz az hrz hru
   by_cases enough:8<=8*a+20*ρ
   .clear * - ha mh yl yh pol uhy enough
    lia
   have cases68:8*a+20*ρ=0\/8*a+20*ρ=4:=by clear * - d enough;lia
   obtain hz|hz:=cases68
   .have aa:a=0:=z0 (by lia)
    lia
   .have choices:a=3\/a=8\/a=13\/a=18\/a=23:=by clear * - ha hz uhy;lia
    clear * - choices hz tt sz pol yl yh az hrz hru mh
    rcases choices with rfl|rfl|rfl|rfl|rfl <;> lia
 have big:64<=τ:=by clear * - dv ht zero;lia
 have hy:=yu (by lia)
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;lia
 have cc:=clip72 s (by lia) (by lia) rfl (by lia) (by lia) pol' pole (by lia)
 by_cases de:8*a+20*ρ-8*τ=0
 . obtain ⟨hH,ho⟩:=pos (by lia) de
   have tiny68:2*a<=τ:=by
    by_contra! large
    have steps:=s.law64 (by lia) (by lia)
    have aa:3<=a:=by clear * - big large;lia
    have th:3<=t:=by clear * - hH tt hy aa;lia
    apply steps.stop3 (by lia) (by clear * - aa de big hy;lia)
      (by clear * - hH de big hy ha;lia) (by clear * - de aa hy;lia) (by clear * - de hy;lia) _ th _
    .unfold ufA
     clear * - de aa th big hy
     lia
    .unfold root1
     clear * - de tt hH big large hy
     lia
   have gap69:a=2->128<=τ:=by clear * - dv de big;lia
   have edge71:a=2->H=2->256<=τ:=by clear * - dv de big tt hy hru;lia
   have hne:3<=a→a≠H:=fun ha3 eq=>ext1 de eq (jl▸by decide) jl.le (by linarith only[big]) ha3
   clear * - edge71 gap69 de hH ho cc hy big ha tiny68 tt hrz hru dv hne except
   by_cases odd:a%2=1
   .lia
   rcases (show a=0\/a=2\/4<=a by clear * - ha odd;lia) with h|h|h
   .clear * - h hH hy de;lia
   .clear * - h hH hy de tt hru;lia
   clear edge71 gap69 ho dv ha
   lia
 have good:4<=8*a+20*ρ-8*τ:=by clear * - de d;lia
 have h:=steepGoodSlope (ex:=0) big dv ha (by lia) good rfl tt az sz hrz hru (by decide) pol' (by lia) slope cc
 clear * - h;lia
def u9RSlope (p:Mix) (r:Rate) (h:ℤ) (l:ℕ) : Prop :=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ}, Site k l a H ρ τ y t φ i m -> h∣τ ->
  Pole72 a H ρ τ -> SlopeGuard k a H ρ τ y ->
  r.den*(a%2)+r.pen k a<=p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
private theorem uBYjNewUnified {h:ℤ} {l:ℕ} (level:64∣h) (hpos:0<h) (h5:¬(5:ℤ)∣h) (jl:l=4):
 u9RSlope ⟨513800,137426,-247826,428000,0,10000,0⟩ uka h l:=by
 intro k a H ρ τ y t φ i m row dv pole slope
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=level.trans dv
 have hq0:0<=ucQ h τ:=by have ht:=row.ht;unfold ucQ;split_ifs <;> lia
 interval_cases k
 .have c:=uDzNNewUnified row dw jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 .have c:=uDzONewUnified row level hpos h5 dv jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 .have c:=uDzPNewUnified row dw jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 .have c:=uDzQNewUnified row dw jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 .by_cases except:a=10/\8*a+20*ρ-8*τ=0/\0<τ
  .obtain ⟨rfl,de,ht⟩:=except
   have big:64<=τ:=by clear * - dw ht;omega
   have hqb:(5:ℤ)∣τ->64<=ucQ h τ:=by
    intro h5t
    have hne:τ≠h:=by intro heq;exact h5 (heq ▸ h5t)
    rcases dv with ⟨q,hq⟩
    rcases level with ⟨q0,hq0x⟩
    have h64:64<=h:=by clear * - hpos hq0x;lia
    have hge2:2<=q:=by
     by_contra hlt
     rcases (show q<=0 \/ q=1 by lia) with hq00|rfl
     . linarith only[mul_nonpos_of_nonneg_of_nonpos hpos.le hq00,hq,big]
     . exact hne (by linarith)
    have hge:64<=τ-h:=by linarith only[mul_le_mul_of_nonneg_left hge2 hpos.le,hq,h64]
    unfold ucQ;split_ifs
    . exact big
    . lia
    . exact le_trans hge (le_max_right _ _)
   have credit:=hqb (by clear * - de;omega)
   have hH:=((row.out rfl).2.2.2.2.2.1 ht de).1
   have hy:=(row.out rfl).2.1 ht
   have cc:=clip72 row (by omega) (by omega) rfl (by omega) (by omega) (by clear * - hH de;omega) pole (by omega)
   simp [uka,Rate.pen,Rate.node,Mix.eval]
   clear * - credit hy de hH cc hi hm big
   rcases cc with c|c|c|c|c <;> lia
  have c:=uDzRNewUnified row dw except jl pole slope;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
theorem steepUnifiedReceipt {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B) (gap:8*U+256<=S)
 (invoice:∀ (p:Mix) (r:Rate),u9RSlope p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (hpos:0<h) (h5:¬(5:ℤ)∣h) (jl:l=4):
 Rate.paid uka 4110398 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBYjNewUnified level hpos h5 jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,gap]
end SteepReceipt76
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaHigh65
end ProofsBetaUniform69
section ProofsBetaMarkedPayer70
section
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADO
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (cut)
open udH (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem uDb0:
  affineMoments 1048575 1830 8304 1831 =
   ![1677196,2046179120,0,2145571247664440,2945332930231360010,0,0,0]:=
 uel' (by decide +kernel)
private theorem uDcm:
  affineMoments 1048575 1830 8304 8305 =
   ![13527853,62099385086,0,65115850853073590,365448865513990948655,0,0,0]:=udB_m uDb0 (by decide +kernel)
private theorem uDbY:
  affineMoments 1048575 1830 8304 10135 =
   ![15202303,77026270221,1022252335,80767807390676910,505304901919884445570,9882189317635527635,9424400467825,935617077985]:=udB_t uDcm (by decide +kernel)
theorem ufc:
  affineMoments 1048575 1830 8304 10135 =
   ![15202303,77026270221,1022252335,80767807390676910,505304901919884445570,9882189317635527635,9424400467825,935617077985]:=
 uDbY
private theorem uBeg:
  affineMoments 1048575 1829 8300 1830 =
   ![1675365,2042828390,0,2142057757630055,2938903243468435460,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBfg:
  affineMoments 1048575 1829 8300 8300 =
   ![13512230,61990632800,0,65001815944991170,364589724729279543845,0,0,0]:=udB_m uBeg (by decide +kernel)
private theorem uBfh:
  affineMoments 1048575 1829 8300 8301 =
   ![13514059,62005813500,0,65017734045821964,364721844966175134045,0,0,0]:=udB_s uBfg (by decide +kernel)
private theorem uBeJ:
  affineMoments 1048575 1829 8300 10129 =
   ![15186679,76909135556,1020576056,80644982931210844,504289177888907282036,9861167174004443991,9404352167324,933570902524]:=udB_t uBfh (by decide +kernel)
private theorem uBeK:
  affineMoments 1048575 1829 8300 10130 =
   ![15186680,76909145685,1020577885,80644993552225190,504289285469161592670,9861186599839682825,9404370693265,933574247765]:=udB_s uBeJ (by decide +kernel)
theorem ufa:
  affineMoments 1048575 1829 8300 10130 =
   ![15186680,76909145685,1020577885,80644993552225190,504289285469161592670,9861186599839682825,9404370693265,933574247765]:=
 uBeK
open ucT.Weighted udo
abbrev base:ℕ:=2790
abbrev slopeCap:ℕ:=1830
abbrev regularDepth:ℕ:=820
abbrev threeDepth:ℕ:=786
abbrev finiteDepth:ℕ:=318
abbrev ordinateCap:ℕ:=8304
abbrev priceDegree:ℕ:=15624
abbrev priceWeight:ℕ:=16874902229
abbrev priceGap:ℕ:=178917899
abbrev auxSeed (q:ℕ):=884167676*q
abbrev priceSeed (q:ℕ):=884244536*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,654,10692900479,101,180,427985,6716979403,(if q=1 then 17407782730 else 31458156520),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  auxSeed q+slopeCap*H<= priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5669469) (three:nFinite<=45000) (hv:nThree<=95315)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W<= priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1<=2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 lia
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite<= fitFinite+45000) (wf:1048574<= WF)
  (gap:G<82131) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= priceGap:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  lia
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
 lia
open uld (finiteOnes uAAl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈uhD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<= A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*threeDepth else 0)+(if i∈F then 2*finiteDepth else 0)):=by
  by_cases hi:i∈A
  .simp only[ite_eq_left hi];split_ifs<;>rfl
  .have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 lia
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (2790+r+t+b) k slopeCap<= l+2*r):
  (2*2790:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>lia
theorem order_sum {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap <=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uhD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)<= L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uhD f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄->ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 3610 s 820 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 318)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 318) ui7)
def NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 /\
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3610/\missed f i marks=820:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  .exact h.2 (ukj.mp ht).2.1
  .exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=318:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  .exact (ukj.mp ht).2.1
  .exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h: ∀ i,m i=3610):
  (∑ i,Fintype.card (ubo.Tests (m i) s 820 J T)) =
   Fintype.card R*Fintype.card (ubo.Tests 3610 s 820 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=uABz f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<= J+4*s /\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1)) /\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) /\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<= wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:Fibre K,L≠0/\Bounds L 0 (ui7 i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=uACU f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 820 J (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 318)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 318) ui7):=by
  rw[uzc _ s J _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(820:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\820=missed f i marks)\/(∃ j,e j=i/\318=missed f i marks):=by
  by_cases hr:i∈regular f
  .obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  .have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   .obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   .by_cases t:i∈uh6 f
    .obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  .simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 820) (fun _=> 318) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=> by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=> exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 3610 s 820 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 318)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 318) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1830:ℤ)*(T+1)-q*localMoment m 1830 -
  ((rankKerD (m-k) 1829:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1829)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 2790 2
 let a:=primaryCost q T H 2790 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 2790 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 3576 3-c)+nReg*(primaryCost q T H 3610 2-c) +
  nFin*(primaryCost q T H 3108 2-c)+nSh*(primaryCost q T H 3108 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 2790 2
 let a:=primaryCost q T H 2790 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 2790 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 3576 3-c else 0) +
    (if i∈regular f then primaryCost q T H 3610 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 3108 2-c else 0) +
    (if i∈uno f then primaryCost q T H 3108 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  .obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uno f
  .obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H<= T)
  (p:q*(1830+2*m)<= T+1) (c:q*(1829+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 1830 q T):ℤ)-Fintype.card (Seeds (m-k) 1829 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 1830 q T p
 have b:=udb (m-k) 1829 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 1830 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 1829 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(1830+2*m)<= T+1/\q*(1829+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>lia
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 1830 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 1829 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1))=683064:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*(i:ℤ)+10134+5*i+1))=7831854944:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=> 318)):ℤ) -
   Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=> 318) (fun _=> 3)) <=
   n*(2049192*((T:ℤ)+1)+7831854944*H):=by
 have single:
   (∑ i:Fin 318,(((ugH 1830 10134 T H i.val).card:ℤ)-(ugN 1830 10134 T H 3 i.val).card)) <=
    2049192*((T:ℤ)+1)+7831854944*H:=by
  have hsum:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H)) =
    2049192*((T:ℤ)+1)+7831854944*H:=by
   have hsplit:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*(i:ℤ)+10134+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=10134+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1830:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=> 318)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugH 1830 10134 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=> 318) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugN 1830 10134 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*(i:ℤ)+10134+5*i+1))=7604604618:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=> 318)):ℤ) -
   Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=> 318) (fun _=> 1)) <=
   n*(683064*((T:ℤ)+1)+7604604618*H):=by
 have single:
   (∑ i:Fin 318,(((ugH 1830 10134 T H i.val).card:ℤ)-(ugN 1830 10134 T H 1 i.val).card)) <=
    683064*((T:ℤ)+1)+7604604618*H:=by
  have hsum:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H)) =
    683064*((T:ℤ)+1)+7604604618*H:=by
   have hsplit:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(10134+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*(i:ℤ)+10134+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=10134+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1830:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1830 10134 T H (fun _=> 318)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugH 1830 10134 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1830 10134 T H (fun _=> 318) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugN 1830 10134 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 1830 10134 T H (fun _=> 318)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 1830 10134 T H (fun _=> 318) ui7) <=
   n₁*(2049192*((T:ℤ)+1)+7831854944*H) +
   n₂*(683064*((T:ℤ)+1)+7604604618*H) +
   n₄*(683064*((T:ℤ)+1)+7604604618*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 11679538479-1640*(n₀+n₁+E)-68*n₃+636*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=884167676*q
 (W+1)*((T+1)*15202303-q*77026270221-h*1022252335) -
  (T+1)*80767807390676910+q*505304901919884445570+h*9882189317635527635 -
  tau*((T+1)*1022252335-q*9424400467825-h*935617077985)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=884167676*q
 (W-WF+2)*((T-H+1)*15186680-q*76909145685-h*1020577885) -
  (T-H+1)*80644993552225190+q*504289285469161592670+h*9861186599839682825 -
  tau*((T-H+1)*1020577885-q*9404370693265-h*933574247765)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=884167676*q
 let c:=primaryCost q T H 2790 2
 let a:=primaryCost q T H 2790 1
 2097152*c+n₀*(primaryCost q T H 2790 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 3576 3-c)+nReg*(primaryCost q T H 3610 2-c) +
  f*(primaryCost q T H 3108 1-a) +
  nReg*3061880*((T:ℤ)+1830*H+1)+f*(2049192*((T:ℤ)+1)+7831854944*H)-r₄*(1366128*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(8304+1830)+1830*tau<= affineWeight n₀ n₁ n₃ E f) /\
 (1048575*(8304+1830-5)+1829*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874)) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 .have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 .have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 lia
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(8304+1830)+1830*tau<= W/\1048575*(8300+1829)+1829*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(8304+1830)+h*1830<= auxSeed q+1/\q*(8304+1830-5)+h*1829<= auxSeed q-H+1/\H<= auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 1830 q (auxSeed q) 8304 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= auxSeed q):
  rectangleDimension 1048575 (W-WF) 1829 q (auxSeed q-H) 8300 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 2788 1829=10579626774/\localMoment 2788 1829=26901786109487:=
 ubt.ubs' (by decide +kernel)
private theorem umn:
  rankKerD 2789 1829=10588158190/\localMoment 2789 1829=26930239186410:=
 ubt.ubs' (by decide +kernel)
private theorem localBaseC:
  rankKerD 2790 1829=10596693265/\localMoment 2790 1829=26958712673235:=
 ubt.ubs' (by decide +kernel)
private theorem localBaseS:
  rankKerD 2790 1830=10601047990/\localMoment 2790 1830=26974215943735:=
 ubt.ubs' (by decide +kernel)
private theorem usM:
  rankKerD 3608 1829=18804043504/\localMoment 3608 1829=57756777038247:=
 ubt.ubs' (by decide +kernel)
private theorem localRegS:
  rankKerD 3610 1830=18835213700/\localMoment 3610 1830=57884486729695:=
 ubt.ubs' (by decide +kernel)
private theorem usO:
  rankKerD 3576 1830=18444878791/\localMoment 3576 1830=56277502168155:=
 ubt.ubs' (by decide +kernel)
private theorem usN:
  rankKerD 3573 1829=18402735814/\localMoment 3573 1829=56105731122042:=
 ubt.ubs' (by decide +kernel)
private theorem umq:
  rankKerD 3108 1830=13502083921/\localMoment 3108 1830=37109124509283:=
 ubt.ubs' (by decide +kernel)
private theorem usL:
  rankKerD 3106 1829=13477041639/\localMoment 3106 1829=37017436972395:=
 ubt.ubs' (by decide +kernel)
private theorem umr:
  rankKerD 3107 1829=13486736617/\localMoment 3107 1829=37052749247308:=
 ubt.ubs' (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=auxSeed q
  primaryCost q T H 3108 2-primaryCost q T H 2790 2 +
   (683064*((T:ℤ)+1)+7604604618*H) <=
  primaryCost q T H 3108 1-primaryCost q T H 2790 1 +
   (2049192*((T:ℤ)+1)+7831854944*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,localBaseS.1,localBaseS.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 1830 q T 8304 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 1829 q (T-H) 8300 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.Tests 3610 1830 820 8304 (T+1830*H)):ℤ)
   = 3061880*((T:ℤ)+1830*H+1):=by
  rw[ubo.card_tests 3610 1830 820 8304 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 1830-1=1829 by decide,show 8304-4=8300 by decide,
  show 8304+1830=10134 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[uASu,Nat.cast_add] at positive
 rw[rr]
 rw[uAX7,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau:0<= tau)
  (hf:0<= f) (hr:0<= r₄) (hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -1133369102983+4000000*t+8990287*n₀+4494194*n₁-4447080*n₃-441041*tau+242892*f+719649*r₄+28*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,
   usO.1,usO.2,usN.1,usN.2] at hfail <;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E)
  (htau:0<= tau) (hf:0<= f) (hr:0<= r₄)
  (tauCap:tau<=426595) (fCap:f<=45000)
  (sumCap:n₀+n₁<=264644) (extCap:E+3*n₃<=285945)
  (hh:4323426*262144+10000000+441041*tau<=4000000*t+8990289*n₀+4494195*n₁-4447079*n₃+242886*f+719648*r₄-0*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr bad
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap,fCap,sumCap,extCap]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=426595)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=529289) (hEn3:E+n₃<=285945) (htau_le:tau<= t)
  (hf:0<= f) (hr:0<= r₄) (hr_le:r₄<= f)
  (mid47:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (ev47:E+3*n₃ <=285945)
  (sh69:1000*t+1278*(2*n₀+n₁)<=317310000+1210*n₃) (fCap:f<=45000)
  (hineq:4323426*262144+10000000+441041*tau<=4000000*t+8990289*n₀+4494195*n₁-4447079*n₃+242886*f+719648*r₄-0*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 .unfold affineWeight; lia
 .unfold affineWeight; lia
 .have sx:n₀+n₁<=264644:=by clear * - ht0 h01;omega
  exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq⟩
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q <=
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have eq:(uhD f).card<=(Az z ∩ uhD f).card+45000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 .intro z hz
  by_cases zz:z∈E'
  .exact Finset.mem_union_left _ zz
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 .rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADO
end
end ProofsBetaMarkedPayer70
