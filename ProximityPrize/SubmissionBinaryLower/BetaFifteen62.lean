import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal10Step63
set_option Elab.async false
set_option linter.all false
section ProofsBetaFifteen62
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem lld{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=3)(OY:aAa a H ρ τ):
 771695*(a%2)<=513401*(8*a+20*ρ-8*τ)+147721*H-254929*a-519274*y-40788*τ+93152*max 0 (τ-32)+56311*φ+7335158+154509*i+942506*m+2808163*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain⟨d,Bk⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have pl:=f.u jl
 have aeE:-1<=φ:=by clear*-pl;lia
 have az:=f.az (by clear*-jl;omega)
 by_cases zero:τ=0
 · subst τ
   simp at hy Bk
   subst y
   by_cases low:8*a+20*ρ= -12
   ·have aa:a=1:=by clear*-low Bk ha;lia
    have rr:ρ= -1:=by clear*-low aa;lia
    subst a;subst ρ
    clear*-tt pl mh hn mn
    by_cases hm:H= -1
    ·have et:t=0:=by lia
     subst t;lia
    ·lia
   clear*-d ha low Bk mh aeE hn mn
   lia
 have EV:32<=τ:=by clear*-dv ht zero;lia
 rw [ite_eq_left (by clear*-EV;lia:0<τ)] at hy
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy EV;lia
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol68 OY (by clear*-d;omega)
 rw [max_eq_right (by clear*-EV;lia:0<=τ-32)]
 by_cases lo:8*a+20*ρ-8*τ= -12
 · have par:a%2=0:=by clear*-az hy dv lo;lia
   have sx78:=f.sz (by clear*-jl;omega)
   have rx78:=f.rz (by clear*-jl;omega)
   have congr78:(a-6*τ)%10=6:=by clear*-lo par;omega
   have t78:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sx78 rx78;omega
   clear*-aeE lo par hy EV mh hn mn cc68 congr78 t78 tt dv
   rcases cc68 with c|c|c|⟨c,hc⟩|c
   ·clear*-aeE lo par hy EV mh hn mn c;omega
   ·clear*-aeE lo par hy EV mh hn mn c;omega
   ·clear*-aeE lo par hy EV mh hn mn c;omega
   · have awT:a<=6*τ-14\/a=6*τ-4:=by clear*-lo hc congr78;omega
     rcases awT with sm|eq
     ·clear*-aeE lo par hy EV hn mn c sm;omega
     · have ord:ρ=1-2*τ:=by clear*-lo eq;omega
       have high:10*τ-1<=H:=by clear*-lo eq ord hy tt t78 c dv;omega
       clear*-aeE eq lo par hy EV high hn mn;omega
   ·clear*-aeE lo c;omega
 have more:-8<=8*a+20*ρ-8*τ:=by clear*-d lo;lia
 clear*-more mh Bk hy EV aeE hn mn cc68
 lia
theorem lle{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=3)(OY:aAa a H ρ τ):
 771695*(a%2)<=513401*(8*a+20*ρ-8*τ)+147721*H-254929*a-519274*y-40788*τ+93152*max 0 (τ-32)+56311*φ+3646831+154509*i+942506*m+2808163*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have pl:=f.u jl
 have aeE:-1<=φ:=by clear*-pl;lia
 by_cases zero:τ=0
 · subst τ
   have az:=f.az (by clear*-jl;omega)
   have sz:=f.sz (by clear*-jl;omega)
   have rz:=f.rz (by clear*-jl;omega)
   simp at hy Bk ⊢;subst y
   have z0:8*a+20*ρ-8*0≠ -8:=fun e=>by have h:=(pos e).1;lia
   have z1:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun e=>(first e).1 rfl
   have hrz:(a+ρ+t)%4=0:=by clear*-az sz rz;omega
   have dd:8*a+20*ρ= -4\/8*a+20*ρ=0\/4<=8*a+20*ρ:=by clear*-d z0;omega
   rcases dd with h|h|h
   · have choices:a=2\/a=7:=by clear*-h ha Bk;omega
     rcases choices with eq|eq
     ·clear*-aeE eq h mh hn mn;omega
     · have arx:9<=H:=by clear*-h eq hrz tt z1;omega
       clear*-aeE h eq arx hn mn;omega
   · have aa:a<=10:=by clear*-h Bk;omega
     clear*-aeE aa h mh hn mn;omega
   ·clear*-aeE h mh Bk hn mn;omega
 have EV:8<=τ:=by clear*-dv ht zero;lia
 rw [ite_eq_left (by clear*-EV;lia:0<τ)] at hy
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy EV;lia
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol68 OY (by clear*-d;omega)
 by_cases low:8*a+20*ρ-8*τ= -8
 · have afX:=s.afX (by clear*-jl;omega) EV (by clear*-low;omega)
   have hh:=(pos low).2
   have up:32<=τ:=by clear*-EV dv;lia
   have az:=f.az (by clear*-jl;omega)
   have rz:=f.rz (by clear*-jl;omega)
   have sz:=f.sz (by clear*-jl;omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;lia
   have third:=afX.third jl
   unfold ayq XB at third
   rw[max_eq_right (sub_nonneg.mpr up)]
   by_contra! no
   have hi:H-a<=11:=by
    have pattern70:64<=τ \/ a<=11\/21<=a:=by
     have phase:τ=32\/64<=τ:=by clear*-dv up;lia
     rcases phase with rfl|h
     ·clear*-az hy low;lia
     ·exact Or.inl h
    have k3T:H-a<=11\/13<=H-a:=by clear*-tt hy;lia
    by_contra! large
    have LS:a<2\/2*a<τ:=by
     by_contra! jR
     obtain⟨aa,bb⟩:=jR
     have q:3<=t+XB (a+y+ρ-2*τ) t:=by
      unfold XB
      clear*-low hy tt aa bb large
      omega
     have law78:=s.aoP (by clear*-jl;omega) EV
     apply law78.stop3 (by clear*-jl;omega) (by clear*-low hy up ha;omega)
      (by clear*-low hy up large ha;omega) (by clear*-low aa hy;omega)
      (by clear*-low hy;omega) _ (by clear*-tt aa large hy;omega) q
     unfold Sk
     clear*-low aa bb tt hy large up
     omega
    have gap:13<=H-a:=by clear*-k3T large;omega
    have small:a<=11\/64<=τ\/21<=a:=by clear*-pattern70;omega
    clear*-tt dv az sz rz hh ha pay no low aeE hy hn mn up cc68 small gap LS
    rcases cc68 with c|c|c|c|c<;>lia
   have ab:a<=H-a+5:=by
    clear*-low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c<;>lia
   have ts:τ=32\/τ=64\/τ=96:=by clear*-no low aeE hy hn mn hh up dv ab;lia
   have odd:=afX.odd (by clear*-jl;omega)
   unfold XB at odd
   rcases ts with rfl|rfl|rfl
   · have span:a=1\/a=11:=by clear*-az hy low ha ab hi;lia
     clear*-span odd third low tt hy no hn mn aeE ab hh hrz pay
     rcases span with rfl|rfl<;>lia
   · have span:a=3:=by clear*-az hy low ha ab no hn mn aeE;omega
     clear*-span third low tt hy no hn mn aeE hh hrz pay
     lia
   · have span:a=5:=by clear*-az hy low ha ab no hn mn aeE;omega
     have charge:=afX.tip (by clear*-jl;omega) (by clear*-span;omega)
       (by clear*-span tt hy low no hn mn aeE;omega) (by clear*-span hy low;omega)
     clear*-span charge low hy no mn hn aeE hh
     lia
 have up:32<=τ:=by clear*-EV dv;lia
 have more: -4<=8*a+20*ρ-8*τ:=by clear*-d low;lia
 have tied72:8*a+20*ρ-8*τ= -4->a<=H+1:=by clear*-tt hy Bk up ha;lia
 have ax78:=f.az (by clear*-jl;omega)
 have sx78:=f.sz (by clear*-jl;omega)
 have rx78:=f.rz (by clear*-jl;omega)
 have px78:=OY.2
 clear*-tt dv ax78 sx78 rx78 px78 pay up more ha mh Bk aeE hn mn hy cc68 tied72
 by_cases near72:8*a+20*ρ-8*τ= -4
 · have h72:=tied72 near72
   have peven:a%2=0:=by clear*-ax78 near72 hy;omega
   rw[peven,max_eq_right (sub_nonneg.mpr up)]
   have bound79:6<=a->1<=i:=fun ha79=>pay (by omega) (by omega) (by omega)
   clear*-aeE tt peven bound79 h72 near72 up hn mn hy cc68
   by_cases h:6<=a
   · have pos79:=bound79 h
     rcases cc68 with c|c|c|⟨c,d⟩|c<;>omega
   ·omega
 have ge72:0<=8*a+20*ρ-8*τ:=by lia
 clear*-up ge72 ha mh Bk aeE hn mn hy cc68
 rcases cc68 with c|c|c|c|c<;>lia
theorem llf{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=3)(OY:aAa a H ρ τ):
 771695*(a%2)+(if 1<=a then 38998 else 0)<=513401*(8*a+20*ρ-8*τ)+147721*H-254929*a-519274*y-40788*τ+93152*max 0 (τ-32)+56311*φ+154509*i+942506*m+2808163*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain⟨d,Bk,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have pl:=f.u jl
 have aeE:-1<=φ:=by clear*-pl;lia
 by_cases zero:τ=0
 · subst τ
   simp at hy Bk ⊢;subst y
   by_cases h:8*a+20*ρ=0
   · have aa:a=0:=by clear*-ha h Bk;omega
     have az:=f.sz (by omega)
     clear*-h aa hn mn mh tt pl az;by_cases hh:H=0<;>omega
   have ge:4<=8*a+20*ρ:=by clear*-d h;omega
   clear*-aeE ge Bk mh hn mn;omega
 have EV:8<=τ:=by clear*-dv ht zero;lia
 rw [ite_eq_left (by clear*-EV;lia:0<τ)] at hy
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy EV;lia
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol68 OY (by clear*-d;omega)
 by_cases low:8*a+20*ρ-8*τ=0
 · have afX:=s.afX (by clear*-jl;omega) EV (by clear*-low;omega)
   have hh:=(pos low).1 (by clear*-EV;omega)
   have up:32<=τ:=by clear*-EV dv;lia
   have az:=f.az (by clear*-jl;omega)
   have rz:=f.rz (by clear*-jl;omega)
   have sz:=f.sz (by clear*-jl;omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;lia
   have third:=afX.third jl
   unfold ayq XB at third
   rw[max_eq_right (sub_nonneg.mpr up)]
   by_contra! no
   have ao:a%2=1:=by clear*-az hy low dv;lia
   have ip:1<=i:=pay (by clear*-ha ao;omega) (by clear*-hh ha;omega) EV
   have hi:H-a<=9:=by
    by_contra! large
    have LS:a<2\/2*a<τ:=by
     by_contra! jR
     obtain⟨aa,bb⟩:=jR
     have q:3<=t+XB (a+y+ρ-2*τ) t:=by
      unfold XB
      clear*-low hy tt aa bb large
      omega
     rcases afX.plus (by omega) aa (by clear*-tt aa large hy;omega) q with lo|⟨hh,_⟩<;>omega
    clear*-no low aeE hy ip mn up cc68 tt hh ha large LS
    rcases LS with LS|LS<;>rcases cc68 with c|c|c|c|c<;>lia
   have ab:a<=H-a+9:=by
    clear*-low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c<;>lia
   have ts:τ=32\/τ=64:=by clear*-no low aeE hy ip mn hh up dv ab;lia
   rcases ts with rfl|rfl
   · have span:a=7\/a=17:=by clear*-az hy low ha ab hi;lia
     clear*-span third low tt hy no hn mn aeE ab hh hrz pay
     rcases span with rfl|rfl<;>lia
   · have span:a=9:=by clear*-az hy low ha ab no ip mn aeE;omega
     clear*-span third low tt hy no hn mn aeE ab hh hrz pay
     lia
 have up:32<=τ:=by clear*-EV dv;lia
 have more:4<=8*a+20*ρ-8*τ:=by clear*-d low;lia
 have ax78:=f.az (by clear*-jl;omega)
 have sx78:=f.sz (by clear*-jl;omega)
 have rx78:=f.rz (by clear*-jl;omega)
 have px78:=OY.2
 clear*-tt dv ax78 sx78 rx78 px78 pay up more ha mh Bk aeE hn mn hy cc68
 by_cases near72:8*a+20*ρ-8*τ=4
 · have fzb:a%2=0:=by clear*-near72 ax78 hy;omega
   rw [fzb,max_eq_right (sub_nonneg.mpr up)]
   have t78:(a+y+ρ-2*τ+t)%4=0:=by clear*-ax78 sx78 rx78;omega
   have cls78:(a-6*τ)%10=8:=by clear*-near72 fzb;omega
   clear*-aeE near72 cc68 hy hn mn up mh tt t78 cls78 dv
   rcases cc68 with c|c|c|⟨c,d78⟩|c
   ·omega
   ·omega
   ·omega
   · have cases78:a<=6*τ-12\/a=6*τ-2\/a=6*τ+8:=by clear*-cls78 near72 d78;omega
     rcases cases78 with low78|eq78|eq78
     · clear*-aeE near72 low78 c up hy hn mn
       omega
     · have ord78:ρ=1-2*τ:=by clear*-eq78 near72;omega
       have lo78:10*τ-7<=H:=by clear*-ord78 eq78 hy tt t78 c near72 dv;omega
       clear*-aeE up hy near72 hn mn eq78 lo78
       omega
     · have ord78:ρ= -3-2*τ:=by clear*-eq78 near72;omega
       have lo78:10*τ+11<=H:=by clear*-ord78 eq78 hy tt t78 c near72 dv;omega
       clear*-aeE up hy near72 hn mn eq78 lo78
       omega
   ·omega
 have ge72:8<=8*a+20*ρ-8*τ:=by lia
 clear*-tt dv ax78 sx78 rx78 px78 pay up ge72 ha mh Bk aeE hn mn hy cc68
 rcases cc68 with c|c|c|c|c<;>lia
theorem llg{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=3)(OY:aAa a H ρ τ):
 771695*(a%2)<=513401*(8*a+20*ρ-8*τ)+147721*H-254929*a-519274*y-40788*τ+93152*max 0 (τ-32)+56311*φ-3960105+2808163*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have pl:=f.u jl
 have aeE:-1<=φ:=by clear*-pl;omega
 grind -ring (liaSteps:=2500)
private theorem m3E{a H ρ y t:ℤ}(ha:0<=a)(tt:2*t=a+H+y)(mh:0<=H)
 (yl:0<=y)(yh:y<=1)(d:0<=8*a+20*ρ-8*0)
 (Bk:a<=8*a+20*ρ-8*0+3*y\/4*a<=8*a+20*ρ-8*0+4*H)
 (z0:8*a+20*ρ-8*0=0->a=0)
 (az:(a+y+ρ-2*0)%2=0)(sz:t%2=0)(rz:(a+y+ρ+t)%4=0)
 (OY:aAa a H ρ 0):
 (771695*(a%2)<=513401*(8*a+20*ρ)+147721*H-254929*a-519274*y-(if a=0 then 0 else 56311)) /\
 (771695*(a%2)<=512655*(8*a+20*ρ)+146935*H-248175*a+202046*y):=by
 have bound78:4*a<=4*(8*a+20*ρ)+45:=by
   have pp:=OY.2
   clear*-pp mh d;omega
 by_cases large78:8<=8*a+20*ρ
 · by_cases hi:16<=8*a+20*ρ
   ·clear*-bound78 hi Bk mh yl yh;rcases Bk with p|p<;>constructor<;>omega
   have lo: -8<=ρ:=by clear*-bound78 hi;omega
   have up:ρ<=0:=by clear*-hi ha;omega
   clear*-ha tt sz hi az rz lo up large78 Bk mh yl yh
   interval_cases ρ<;>constructor<;>omega
 have ds:8*a+20*ρ=0\/8*a+20*ρ=4:=by clear*-d large78;omega
 rcases ds with h|h
 · have aa:a=0:=z0 (by clear*-h;omega)
   have yy:y=0:=by clear*-aa h az yl yh;omega
   clear*-aa yy mh h;constructor<;>omega
 have cases78:a=3\/a=8\/a=13:=by clear*-h ha bound78;omega
 rcases cases78 with e|e|e
 ·clear*-h e mh yh yl tt az sz rz;constructor<;>omega
 · have hh:7<=H:=by clear*-e h Bk yh;omega
   clear*-e h hh yh yl;constructor<;>omega
 · have yy:y=0:=by clear*-e h az yl yh;omega
   have hh:14<=H:=by clear*-e h yy tt sz Bk;omega
   clear*-e h yy hh tt sz;constructor<;>omega
theorem llh{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=3)(OY:aAa a H ρ τ)
 (g:8<=τ->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
 let j:=min a (-a-4*ρ-2+(if (4:ℕ)=4 then 0 else ubQ.ufX 4))-1
 4*j<=8*a+20*ρ-8*τ+12*y/\(1<=j->8<=8*a+20*ρ-8*τ+12*y)):
 771695*(a%2)<=513401*(8*a+20*ρ-8*τ)+147721*H-254929*a-519274*y-40788*τ+93152*max 0 (τ-32)+56311*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by clear*-jl;omega)
 have pl:=f.u jl
 have aeE:-1<=φ:=by clear*-pl;omega
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 by_cases zero:τ=0
 · subst τ
   have cx6:=m3E ha tt mh yl yh d Bk (fun e=>ext0 e rfl) az sz (by clear*-az sz rz;omega) OY
   have h:=cx6.1
   by_cases h0:a=0
   ·have h1:ρ=0->H=0->0<=φ:=by
     clear*-h0 pl tt yl yh
     omega
    clear*-h1 aeE tt h0 mh d yl yh az
    omega
   clear*-h aeE h0
   omega
 have EV:32<=τ:=by clear*-dv ht zero;omega
 have sy:=yu (by clear*-EV;omega)
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk sy EV;omega
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl yl yh pol68 OY (by clear*-d;omega)
 have law:=s.aoP (by clear*-jl;omega) (by clear*-EV;omega)
 rw[max_eq_right (by clear*-EV;omega:0<=τ-32)]
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 by_contra! no
 have dd:8*a+20*ρ-8*τ=0\/8*a+20*ρ-8*τ=4:=by
  have even72:a%2=1->1<=H:=by clear*-tt sy mh;omega
  clear*-tt dv az sz ha no d aeE EV Bk sy mh cc68 even72 g
  by_cases e:8*a+20*ρ-8*τ=8
  · have ev:a%2=0:=by clear*-e az sy;omega
    rcases cc68 with c|c|c|⟨c,h⟩|c
    ·clear*-e ev sy c no aeE mh EV;omega
    ·clear*-e ev sy c no aeE mh EV;omega
    ·clear*-e ev sy c no aeE ha mh EV;omega
    ·have choice:a<=6*τ+6\/a=6*τ+16:=by clear*-ev e h;omega
     rcases choice with v|v
     ·clear*-ev e sy no aeE c v EV;omega
     have hi:10*τ+20<=H:=by clear*-c e v tt sz sy;omega
     clear*-e sy v hi EV g
     have w:=(g (by omega) (by omega) (by omega) (by omega)).1
     simp only[if_pos rfl] at w;omega
    ·clear*-e c;omega
  by_contra! jR
  have hi:12<=8*a+20*ρ-8*τ:=by omega
  clear*-hi no aeE EV Bk sy mh cc68
  rcases cc68 with c|c|c|c|c<;>omega
 have hi:H-a<=19:=by
  have phase70:8*a+20*ρ-8*τ=0->a%2=0:=by
   intro de
   clear*-az sy de dv;omega
  by_contra! large
  have LS:a<3\/2*a<τ:=by
   by_contra! jR
   obtain⟨aa,bb⟩:=jR
   have step:=s.aoP (by omega) (by omega)
   apply step.stop3 (by omega) (by clear*-aa dd sy EV;omega)
    (by clear*-aa dd sy EV large;omega)
    (by clear*-dd sy aa;omega) (by clear*-dd sy;omega) _ (by clear*-tt aa sy large;omega) _
   ·unfold Sk
    clear*-tt aa sy dd EV large
    omega
   ·unfold XB
    clear*-tt aa sy dd bb large
    omega
  clear*-dd EV no aeE cc68 sy phase70 ha large LS dv az tt sz hrz
  rcases LS with LS|LS<;>rcases cc68 with c|c|c|c|c<;>lia
 have lo: -4<=H-a:=by clear*-dd Bk sy mh;omega
 have ab:4*a<=8*a+20*ρ-8*τ \/ 2*a<=2*(H-a)+(8*a+20*ρ-8*τ)+4:=by
  by_cases jS:4*a<=8*a+20*ρ-8*τ
  ·exact Or.inl jS
  right
  have q:=law.cap (by clear*-jl;omega) (by clear*-dd ha sy EV;omega)
    (by clear*-dd ha sy EV lo;omega) (by clear*-jS sy;omega)
  unfold Sk at q
  clear*-dd tt ha EV hi sy q
  omega
 rcases dd with de|de
 · have hH:=(pos (by clear*-EV;omega) de).1
   have pat:(τ-a)%10=0:=by clear*-az sy de dv;omega
   have low:τ<=96:=by clear*-dv EV pat no aeE de hH ab sy;omega
   have ts:τ=32\/τ=64\/τ=96:=by clear*-low dv EV;omega
   rcases ts with rfl|rfl|rfl
   · have Tj:a=2/\ρ=12/\(t=2\/t=6):=by
      have small:a<=12:=by
       by_contra! high78
       have strong78:22<=a:=by clear*-pat high78;omega
       apply law.stop3 (by clear*-jl;omega) (by clear*-de sy ha;omega)
        (by clear*-de sy ha hH;omega) (by clear*-de sy strong78;omega)
        (by clear*-de sy;omega) _ (by clear*-tt hH strong78 sy;omega) _
       · unfold Sk
         clear*-de tt sy strong78 hH
         omega
       · unfold XB
         clear*-de tt sy strong78 hH
         omega
      have awT:a=2\/a=12:=by clear*-pat ha small;omega
      have ban:a=12->20<=t->False:=by
       intro e ht
       apply law.stop3 (by clear*-jl;omega) (by clear*-e de sy;omega)
        (by clear*-e de sy hH;omega) (by clear*-e de sy;omega)
        (by clear*-de sy;omega) _ (by clear*-ht;omega) _
       ·unfold Sk;clear*-de sy e ht;omega
       ·unfold XB;clear*-de sy e ht;omega
      clear*-awT hH no aeE de ab sy hrz tt sz ban
      rcases awT with rfl|rfl<;>lia
     obtain⟨rfl,rfl,small|large⟩:=Tj
     ·exact ext2 de (by omega) (by omega) (by omega) rfl rfl
     · subst t;subst y
       have paid:=law.three jl
       norm_num[afN,Sk,ayq,XB] at paid
       clear*-paid no tt
       omega
   · have sm:a=4:=by clear*-ha pat no aeE de ab sy hH;omega
     clear*-hH no aeE de ab hrz sy tt sz sm
     subst a
     omega
   · clear*-ha hH pat no aeE de ab hrz sy tt sz
     lia
 · have pat:(τ-a-7)%10=0:=by clear*-az sy de dv;omega
   have ts:τ=32\/τ=64:=by clear*-de EV dv lo no aeE ab Bk sy mh;omega
   clear*-de ts pat ha tt sy Bk hrz no aeE ab
   rcases ts with rfl|rfl<;>lia
def bI4:KP:=⟨513401,147721,-254929,-519274,-40788,93152,56311⟩
theorem i93{k l:ℕ}{a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m)(cap:k<=3)(level:h=32)(dv:h∣τ)(jl:l=3)(OY:aAa a H ρ τ):
 uka.den*(a%2)+uka.Qi k a <=
 bI4.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+uka.node k+(uka.i*i+uka.m*m)+2808163*y:=by
 subst h
 interval_cases k
 ·have c:=lld row dv jl OY;simp[uka,bI4,tK.Qi,tK.node,KP.eval];lia
 ·have c:=lle row dv jl OY;simp[uka,bI4,tK.Qi,tK.node,KP.eval];lia
 ·have c:=llf row dv jl OY;simp[uka,bI4,tK.Qi,tK.node,KP.eval];lia
 ·have hi:=row.nn;have hm:=row.mn;have c:=llg row dv jl OY;simp[uka,bI4,tK.Qi,tK.node,KP.eval];lia
theorem l8t{l:ℕ}{a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(level:h=32)(dv:h∣τ)(jl:l=3)(OY:aAa a H ρ τ)
 (g:8<=τ->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
 let j:=min a (-a-4*ρ-2+(if (4:ℕ)=4 then 0 else ubQ.ufX 4))-1
 4*j<=8*a+20*ρ-8*τ+12*y/\(1<=j->8<=8*a+20*ρ-8*τ+12*y)):
 uka.den*(a%2)<=bI4.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=llh s dv jl OY g
 simp only[uka,bI4,KP.eval]
 omega
theorem i5V{W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Pl W A R H Y₀ S U C B)(narrow:3*Yn<=S+4550)(source:8*U+128<=S)
 (data:uka.den*den+uka.e*E <=
 bI4.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (uka.z*n0+uka.o*n1-uka.v*v)+(uka.i*i+uka.m*m)+2808163*Yn):
 tK.paid uka 4131756 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid
 simp only[bI4,KP.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow,source]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBetaFifteen62
section ProofsBetaLocal64high32L4
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem lpp{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=4)(OY:aAa a H ρ τ):
 771695*(a%2)<=512655*(8*a+20*ρ-8*τ)+146935*H-248175*a+202046*y-30401*τ+61712*max 0 (τ-32)+7335158+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;lia
 have uz:=f.uz (by clear*-jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;lia
 obtain⟨d,Bk⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy Bk ⊢;subst y
   clear*-ha tt hn mn mh d Bk hrz az sz hru
   lia
 have EV:32<=τ:=by clear*-dv ht zero;lia
 rw[max_eq_right (by clear*-EV;lia:0<=τ-32)]
 rw[ite_eq_left (by clear*-EV;lia:0<τ)] at hy
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy EV;lia
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol68 OY (by clear*-d;omega)
 rcases Bk with ⟨z,_⟩|⟨_,Bk⟩
 ·exact(zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.aoP (by clear*-jl;omega) (by clear*-EV;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    lia
   have stopB:2<=a->3<=t->t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    lia
   have compact64:4*a<=τ+4:=by clear*-ha Bk mh EV de hy tt stopB;lia
   have pattern64:(τ-a-4)%10=0:=by clear*-az hy de dv;lia
   clear*-ha hn mn tt mh de dv EV hy Bk hru stopB compact64 pattern64
   by_contra! no
   have par78:a%2=0:=by clear*-pattern64 dv;omega
   have top:τ<=143:=by clear*-no hy de hn mn compact64 par78 ha Bk;omega
   have branches:τ=32\/τ=64\/τ=96\/τ=128:=by clear*-EV dv top;omega
   rcases branches with rfl|rfl|rfl|rfl<;>
    (first | (clear*-no hy de hn mn compact64 par78 ha pattern64 Bk;omega) | omega)
 have ge8:-8<=8*a+20*ρ-8*τ:=by clear*-de d;lia
 clear*-ha hn mn mh ge8 EV hy Bk cc68
 lia
theorem lpq{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=4)(OY:aAa a H ρ τ):
 771695*(a%2)<=512655*(8*a+20*ρ-8*τ)+146935*H-248175*a+202046*y-30401*τ+61712*max 0 (τ-32)+3646831+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;lia
 have uz:=f.uz (by clear*-jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;lia
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy Bk ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;lia
   have first0:8*a+20*ρ-8*0= -4->a=7->5<=H:=fun eq=>(first eq).1 rfl
   clear*-ha tt hn mn mh d Bk hrz az sz hru ex first0
   by_cases neg:8*a+20*ρ= -4
   ·have aa:a=7:=by clear*-ha neg az Bk;lia
    subst a
    lia
   ·have ge0:0<=8*a+20*ρ:=by clear*-d ex neg;lia
    clear*-ha hn mn mh ge0 Bk
    lia
 have EV:32<=τ:=by clear*-dv ht zero;lia
 rw[max_eq_right (by clear*-EV;lia:0<=τ-32)]
 rw[ite_eq_left (by clear*-EV;lia:0<τ)] at hy
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy EV;lia
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol68 OY (by clear*-d;omega)
 rcases Bk with ⟨z,_⟩|⟨_,Bk⟩
 ·exact(zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2<=a->1<=i:=fun aa=>s.one rfl aa (by clear*-hH aa;omega) (by clear*-EV;omega)
   have steps:=s.aoP (by clear*-jl;omega) (by clear*-EV;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    lia
   have stopB:2<=a->3<=t->t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    lia
   have cp:2<=a->4*(Sk a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.cap (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega) (by clear*-de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear*-b;lia
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold Sk at b
    have st:=stop aa (by clear*-aa hH tt hy;omega)
    clear*-de aa b EV hy st tt hH
    lia
   have afX:=s.afX (by clear*-jl;omega) (by clear*-EV;omega) (Or.inl ⟨rfl,de⟩)
   have odd:=afX.odd (by clear*-jl;omega)
   simp only[XB] at odd
   have more:=afX.more (by clear*-jl;omega)
   simp only[ayq,XB] at more
   have small:2*a<=τ:=by clear*-de ha hH EV tt hy stop;lia
   have residue:(τ-a-1)%10=0:=by clear*-de az hy dv;lia
   have compact64:4*a<=τ+4:=by clear*-ha hH mh EV de hy tt stopB;lia
   have pattern64:(τ-a-1)%10=0:=by clear*-az hy de dv;lia
   clear*-odd ha hn mn tt mh de dv EV hy hH hru stopB tip more pay compact64 pattern64
   by_contra! no
   have top:τ<=191:=by clear*-ha hn mn mh de EV hy hH no compact64 pattern64 tip tt;lia
   have branches:τ=32\/τ=64\/τ=96\/τ=128\/τ=160:=by clear*-EV dv top;lia
   rcases branches with rfl|rfl|rfl|rfl|rfl
   · have pick64:a=1:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl;omega
   · have pick64:a=3\/a=13:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl<;>lia
   · have pick64:a=5\/a=15\/a=25:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl<;>omega
   · have pick64:a=7\/a=17\/a=27:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl<;>lia
   · have pick64:a=9\/a=19\/a=29\/a=39:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl|rfl<;>lia
 have ge12:-4<=8*a+20*ρ-8*τ:=by clear*-de d;lia
 by_cases de:8*a+20*ρ-8*τ= -4
 · have jR:=s.fresh1 rfl
   have charge:=s.one rfl
   clear*-charge ha hn mn tt mh de hrz az sz dv EV hy Bk hru jR cc68
   by_contra! no
   have even68:a%2=0:=by clear*-az de hy;lia
   have top:τ<=319:=by clear*-even68 ha hn mn mh de EV hy Bk no cc68;rcases cc68 with c|c|c|c|c<;>omega
   have branches:τ=32\/τ=64\/τ=96\/τ=128\/τ=160\/τ=192\/τ=224\/τ=256\/τ=288:=by clear*-EV dv top;omega
   clear*-branches charge EV hru sz hrz even68 hn mn mh de hy Bk tt no cc68 ha
   have pay:6<=a->1<=i:=by clear*-charge EV Bk de;omega
   clear*-pay EV branches even68 hn mn mh de hy Bk tt no cc68 ha hru sz hrz
   rcases cc68 with c|c|c|c|c<;>omega
 have ge16:0<=8*a+20*ρ-8*τ:=by clear*-de ge12;lia
 clear*-ha hn mn mh ge16 EV hy Bk cc68
 lia
theorem lpr{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=4)(OY:aAa a H ρ τ):
 771695*(a%2)+(if 1<=a then 38998 else 0)<=512655*(8*a+20*ρ-8*τ)+146935*H-248175*a+202046*y-30401*τ+61712*max 0 (τ-32)+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;lia
 have uz:=f.uz (by clear*-jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;lia
 obtain⟨d,Bk,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy Bk ⊢;subst y
   have z0:8*a+20*ρ-8*0=0->a=0:=fun e=>(pos e).2 rfl
   clear*-ha tt hn mn mh d Bk hrz az sz hru z0
   lia
 have EV:32<=τ:=by clear*-dv ht zero;lia
 rw[max_eq_right (by clear*-EV;lia:0<=τ-32)]
 rw[ite_eq_left (by clear*-EV;lia:0<τ)] at hy
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy EV;lia
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol68 OY (by clear*-d;omega)
 rcases Bk with ⟨z,_⟩|⟨_,Bk⟩
 ·exact(zero z).elim
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by clear*-EV;omega)
   have pay:1<=a->1<=i:=fun aa=>s.two rfl aa (by clear*-hH aa;omega) (by clear*-EV;omega)
   have afX:=s.afX (by clear*-jl;omega) (by clear*-EV;omega) (Or.inr ⟨rfl,de⟩)
   have plus:=afX.plus (by clear*-jl;omega)
   have invalid:5<=a->3*a>=2*t+3->a+y+ρ-2*τ<=-5->False:=by
    intro aa aSv neg
    have impossible:=afX.tip (by clear*-jl;omega) aa aSv neg
    lia
   have odd:=afX.odd (by clear*-jl;omega)
   simp only[XB] at plus odd
   have more:=afX.more (by clear*-jl;omega)
   have higher:=afX.higher (by clear*-jl;omega)
   simp only[ayq,XB] at more higher
   have small:2*a<=τ:=by clear*-de ha hH EV tt hy plus;lia
   have residue:(τ-a-5)%10=0:=by clear*-de az hy dv;lia
   have compact64:4*a<=τ+4:=by clear*-ha hH mh EV de hy tt higher;lia
   have pattern64:(τ-a-5)%10=0:=by clear*-az hy de dv;lia
   clear*-ha hn mn tt mh de dv EV hy hH hru more higher pay invalid compact64 pattern64
   by_contra! no
   have top:τ<=159:=by
    by_contra! large
    have gbe:a<=4\/2*a<=H+3:=by
     clear*-invalid de compact64 hy tt large
     by_contra! outside
     exact invalid (by omega) (by omega) (by omega)
    clear*-ha hn mn mh de EV hy hH no compact64 pay large gbe
    lia
   have branches:τ=32\/τ=64\/τ=96\/τ=128:=by clear*-EV dv top;lia
   rcases branches with rfl|rfl|rfl|rfl
   · have pick64:a=7:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl;lia
   · have pick64:a=9:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl;omega
   · have pick64:a=1\/a=11\/a=21:=by clear*-ha compact64 pattern64;lia
     obtain rfl|rfl|rfl:=pick64
     ·lia
     · have fix:t=14:=by clear*-hn mn hH pay no hru de tt hy;lia
       exact invalid (by decide) (by omega) (by clear*-de hy;omega)
     ·omega
   · have pick64:a=3\/a=13\/a=23\/a=33:=by clear*-ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl|rfl<;>omega
 have ge20:4<=8*a+20*ρ-8*τ:=by clear*-de d;lia
 by_cases de:8*a+20*ρ-8*τ=4
 · have charge:=s.two rfl
   clear*-charge ha hn mn tt mh de hrz az sz dv EV hy Bk hru cc68
   by_contra! no
   have even68:a%2=0:=by clear*-az de hy;lia
   clear*-EV even68 hn mn mh de hy Bk tt no cc68 ha hru sz dv
   rcases cc68 with c|c|c|⟨c,d⟩|c
   ·clear*-EV even68 hn mn mh de hy no c;omega
   ·clear*-EV even68 hn mn mh de hy no c;omega
   ·clear*-EV even68 hn mn mh de hy no c Bk tt hru sz dv ha;omega
   ·have pos:a<=6*τ-12\/a=6*τ-2\/a=6*τ+8:=by clear*-de d even68;omega
    rcases pos with p|p|p
    ·clear*-EV even68 hn mn mh de hy no c p;omega
    ·have h:10*τ+1<=H:=by clear*-p tt c de hy hru dv sz;omega
     clear*-EV even68 hn mn de hy no h p;omega
    ·have h:10*τ+19<=H:=by clear*-p tt c de hy hru dv sz;omega
     clear*-EV even68 hn mn de hy no h p;omega
   ·clear*-de c;omega
 have ge24:8<=8*a+20*ρ-8*τ:=by clear*-de ge20;lia
 clear*-ha hn mn mh ge24 EV hy Bk cc68 dv tt sz az hru
 by_cases hi:12<=8*a+20*ρ-8*τ
 ·clear*-ha hn mn mh hi EV hy Bk cc68;rcases cc68 with h|h|h|h|h<;>omega
 have de:8*a+20*ρ-8*τ=8:=by clear*-hi ge24;omega
 rcases cc68 with c|c|c|⟨c,d⟩|c
 ·clear*-hn mn mh de EV hy c;omega
 ·clear*-hn mn mh de EV hy c;omega
 ·clear*-ha hn mn mh de EV hy Bk c;omega
 ·have pick:a<=6*τ+1\/a=6*τ+11:=by clear*-d de az hy;omega
  rcases pick with v|v
  ·clear*-hn mn mh de EV c hy v;omega
  clear*-de EV c v hn mn tt hru sz dv hy;omega
 ·clear*-c de;omega
theorem lps{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=4)(OY:aAa a H ρ τ):
 771695*(a%2)<=512655*(8*a+20*ρ-8*τ)+146935*H-248175*a+202046*y-30401*τ+61712*max 0 (τ-32)-3960105:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;lia
 have uz:=f.uz (by clear*-jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;lia
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear*-ha ht tt mh d sim hy
 lia
theorem lpt{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:32∣τ)(jl:l=4)(OY:aAa a H ρ τ):
 771695*(a%2)<=512655*(8*a+20*ρ-8*τ)+146935*H-248175*a+202046*y-30401*τ+61712*max 0 (τ-32):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear*-jl;omega)
 have az:=f.az (by clear*-jl;omega)
 have sz:=f.sz (by clear*-jl;omega)
 have rz:=f.rz (by clear*-jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have uz:=f.uz (by clear*-jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz uz;omega
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have cx6:=m3E ha tt mh yl yh d Bk (fun e=>ext0 e rfl) az sz (by clear*-az sz rz;omega) OY
   simpa only [mul_zero,zero_mul,sub_zero,add_zero,show max (0:ℤ) (0-32)=0 by decide] using cx6.2
 have EV:32<=τ:=by clear*-dv ht zero;omega
 rw[max_eq_right (by clear*-EV;omega:0<=τ-32)]
 have hy:=yu (by clear*-EV;omega)
 have pol68:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy EV;omega
 have cc68:=a2t s (by clear*-jl;omega) (by clear*-dv EV;omega) rfl (by clear*-hy;omega) (by clear*-hy;omega) pol68 OY (by clear*-d;omega)
 by_cases de:8*a+20*ρ-8*τ=0
 · obtain⟨hH,ho⟩:=pos (by clear*-EV;omega) de
   have ex:3<=a->a≠H:=fun aa eq=>ext1 de eq (by clear*-jl;omega) (by clear*-jl;omega) (by clear*-EV;omega) aa
   have ex2:τ=32->a=2->a≠H:=fun et aa eq=>ext2 de eq (by clear*-jl;omega) (by clear*-jl;omega) et aa
   have steps:=s.aoP (by clear*-jl;omega) (by clear*-EV;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    omega
   have stopB:2<=a->3<=t->t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    omega
   have compact64:4*a<=τ+4:=by clear*-ha hH mh EV de hy tt stopB;omega
   have pattern64:(τ-a-0)%10=0:=by clear*-az hy de dv;omega
   clear*-ha hn mn tt mh de dv EV hy hH hru stopB ex ex2 compact64 pattern64
   by_contra! no
   have par78:a%2=0:=by clear*-pattern64 dv;omega
   have div4:(3*a-t)%8=0:=by clear*-hru hy de;omega
   have hi4:4*a<=τ:=by clear*-compact64 par78 dv;omega
   have KI:t=a\/t=a+4:=by
    have cap:t<=a+7:=by clear*-div4 dv hi4 tt no de hy par78 EV;omega
    clear*-cap div4 tt hH hy par78;omega
   rcases KI with h|h
   · have small:a<=2:=by clear*-h tt hy ex;omega
     have z:a=0:=by clear*-small ha h div4;omega
     clear*-z no hy de dv EV par78 hH pattern64;omega
   · have aa:2<=a:=by clear*-h div4 ha;omega
     have top:=stopB aa (by clear*-h aa;omega)
     have tight:38*a<=8*τ-85:=by clear*-top h hy de;omega
     have short:τ=32:=by clear*-tight dv EV h no tt hy de par78;omega
     clear*-short pattern64 h tt hy de no par78 aa tight;omega
 have ge20:4<=8*a+20*ρ-8*τ:=by clear*-de d;omega
 by_cases de:8*a+20*ρ-8*τ=4
 · have steps:=s.aoP (by clear*-jl;omega) (by clear*-EV;omega)
   have stop:2<=a->3<=t->t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    omega
   have stopB:2<=a->3<=t->t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear*-jl;omega) (by clear*-de aa EV hy;omega) (by clear*-de aa EV hy mh Bk;omega)
      (by clear*-de aa hy;omega) (by clear*-de hy;omega) _ th n
    unfold Sk
    clear*-de aa th EV hy
    omega
   have compact64:4*a<=τ+4:=by clear*-ha Bk mh EV de hy tt stopB;omega
   have pattern64:(τ-a-7)%10=0:=by clear*-az hy de dv;omega
   clear*-ha hn mn tt mh de dv EV hy Bk hru stopB compact64 pattern64
   by_contra! no
   have top:τ<=95:=by clear*-tt hru stopB ha hn mn mh de EV hy Bk no compact64 pattern64;lia
   have branches:τ=32\/τ=64:=by clear*-EV dv top;omega
   rcases branches with rfl|rfl
   · have pick64:a=5:=by clear*-ha compact64 pattern64;omega
     rcases pick64 with rfl;lia
   · have pick64:a=7\/a=17:=by clear*-ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl<;>omega
 have ge24:8<=8*a+20*ρ-8*τ:=by clear*-de ge20;omega
 clear*-ha hn mn mh ge24 EV hy Bk cc68
 lia
theorem ll0{h:ℤ}{l:ℕ}(level:h=32)(jl:l=4):
 u9R ⟨512655,146935,-248175,202046,-30401,61712,0⟩ uka h l:=by
 intro k a H ρ τ y t φ i m row dv OY
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 have bonus68:max 0 (τ-32)<=BG 32 τ:=by unfold BG;split_ifs<;>lia
 interval_cases k
 ·have c:=lpp row dw jl OY;simp [uka,tK.Qi,tK.node,KP.eval];lia
 ·have c:=lpq row dw jl OY;simp [uka,tK.Qi,tK.node,KP.eval];lia
 ·have c:=lpr row dw jl OY;simp [uka,tK.Qi,tK.node,KP.eval];lia
 ·have c:=lps row dw jl OY;simp [uka,tK.Qi,tK.node,KP.eval];lia
 ·have c:=lpt row dw jl OY;simp [uka,tK.Qi,tK.node,KP.eval];lia
theorem maN{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),u9R p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32)(jl:l=4)(source:8*U+128<=S):
 tK.paid uka 4131756 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (ll0 level jl)
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid;simp only[tK.total,KP.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,source]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBetaLocal64high32L4
