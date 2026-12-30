import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal10Step63
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
set_option Elab.async false
set_option linter.all false
section ProofsBetaFifteen62
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem uBYC {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤513600*(8*a+20*ρ-8*τ)+145607*H-254407*a-129279*y-16872*τ+90477*max 0 (τ-32)+0*φ+7335158+154509*i+942506*m+1640000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;lia
 have az:=f.az (by clear * - jl;omega)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol
   subst y
   by_cases low:8*a+20*ρ= -12
   ·have aa:a=1:=by clear * - low pol ha;lia
    have rr:ρ= -1:=by clear * - low aa;lia
    subst a;subst ρ
    clear * - tt pl mh hn mn
    by_cases hm:H= -1
    ·have et:t=0:=by lia
     subst t;lia
    ·lia
   clear * - d ha low pol mh weak hn mn
   lia
 have big:32≤τ:=by clear * - dv ht zero;lia
 rw [ite_eq_left (by clear * - big;lia:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;lia
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol68 pole (by clear * - d;omega)
 rw [max_eq_right (by clear * - big;lia:0≤τ-32)]
 by_cases lo:8*a+20*ρ-8*τ= -12
 · have par:a%2=0:=by clear * - az hy dv lo;lia
   have sx78:=f.sz (by clear * - jl;omega)
   have rx78:=f.rz (by clear * - jl;omega)
   have congr78:(a-6*τ)%10=6:=by clear * - lo par;omega
   have t78:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sx78 rx78;omega
   clear * - lo par hy big mh hn mn cc68 congr78 t78 tt dv
   rcases cc68 with c|c|c|⟨c,hc⟩|c
   · clear * - lo par hy big mh hn mn c;omega
   · clear * - lo par hy big mh hn mn c;omega
   · clear * - lo par hy big mh hn mn c;omega
   · have vals:a≤6*τ-14 ∨ a=6*τ-4:=by clear * - lo hc congr78;omega
     rcases vals with sm|eq
     · clear * - lo par hy big hn mn c sm;omega
     · have ord:ρ=1-2*τ:=by clear * - lo eq;omega
       have high:10*τ-1≤H:=by clear * - lo eq ord hy tt t78 c dv;omega
       clear * - eq lo par hy big high hn mn;omega
   · clear * - lo c;omega
 have more:-8≤8*a+20*ρ-8*τ:=by clear * - d lo;lia
 clear * - more mh pol hy big weak hn mn cc68
 lia
theorem uBYD {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤513600*(8*a+20*ρ-8*τ)+145607*H-254407*a-129279*y-16872*τ+90477*max 0 (τ-32)+0*φ+3646831+154509*i+942506*m+1640000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;lia
 by_cases zero:τ=0
 · subst τ
   have az:=f.az (by clear * - jl;omega)
   have sz:=f.sz (by clear * - jl;omega)
   have rz:=f.rz (by clear * - jl;omega)
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0≠ -8:=fun e=>by have h:=(pos e).1;lia
   have z1:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun e=>(first e).1 rfl
   have hrz:(a+ρ+t)%4=0:=by clear * - az sz rz;omega
   have dd:8*a+20*ρ= -4 ∨ 8*a+20*ρ=0 ∨ 4≤8*a+20*ρ:=by clear * - d z0;omega
   rcases dd with h|h|h
   · have choices:a=2 ∨ a=7:=by clear * - h ha pol;omega
     rcases choices with eq|eq
     · clear * - eq h mh hn mn;omega
     · have tall:9≤H:=by clear * - h eq hrz tt z1;omega
       clear * - h eq tall hn mn;omega
   · have aa:a≤10:=by clear * - h pol;omega
     clear * - aa h mh hn mn;omega
   · clear * - h mh pol hn mn;omega
 have big:8≤τ:=by clear * - dv ht zero;lia
 rw [ite_eq_left (by clear * - big;lia:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;lia
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol68 pole (by clear * - d;omega)
 by_cases low:8*a+20*ρ-8*τ= -8
 · have hard:=s.hard (by clear * - jl;omega) big (by clear * - low;omega)
   have hh:=(pos low).2
   have up:32≤τ:=by clear * - big dv;lia
   have az:=f.az (by clear * - jl;omega)
   have rz:=f.rz (by clear * - jl;omega)
   have sz:=f.sz (by clear * - jl;omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (sub_nonneg.mpr up)]
   by_contra! no
   have hi:H-a≤11:=by
    have pattern70:64≤τ ∨ a≤11 ∨ 21≤a:=by
     have phase:τ=32∨64≤τ:=by clear * - dv up;lia
     rcases phase with rfl|h
     ·clear * - az hy low;lia
     ·exact Or.inl h
    have uAjZ:H-a≤11∨13≤H-a:=by clear * - tt hy;lia
    by_contra! large
    have jet:a<2∨2*a<τ:=by
     by_contra! bad
     obtain ⟨aa,bb⟩:=bad
     have q:3≤t+root1 (a+y+ρ-2*τ) t:=by
      unfold root1
      clear * - low hy tt aa bb large
      omega
     have law78:=s.law64 (by clear * - jl;omega) big
     apply law78.stop3 (by clear * - jl;omega) (by clear * - low hy up ha;omega)
      (by clear * - low hy up large ha;omega) (by clear * - low aa hy;omega)
      (by clear * - low hy;omega) _ (by clear * - tt aa large hy;omega) q
     unfold ufA
     clear * - low aa bb tt hy large up
     omega
    have gap:13≤H-a:=by clear * - uAjZ large;omega
    have small:a≤11∨64≤τ∨21≤a:=by clear * - pattern70;omega
    clear * - tt dv az sz rz hh ha pay no low weak hy hn mn up cc68 small gap jet
    rcases cc68 with c|c|c|c|c <;> lia
   have ab:a≤H-a+5:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> lia
   have ts:τ=32∨τ=64∨τ=96:=by clear * - no low weak hy hn mn hh up dv ab;lia
   have odd:=hard.odd (by clear * - jl;omega)
   unfold root1 at odd
   rcases ts with rfl|rfl|rfl
   · have span:a=1∨a=11:=by clear * - az hy low ha ab hi;lia
     clear * - span odd third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> lia
   · have span:a=3:=by clear * - az hy low ha ab no hn mn weak;omega
     clear * - span third low tt hy no hn mn weak hh hrz pay
     lia
   · have span:a=5:=by clear * - az hy low ha ab no hn mn weak;omega
     have charge:=hard.tip (by clear * - jl;omega) (by clear * - span;omega)
       (by clear * - span tt hy low no hn mn weak;omega) (by clear * - span hy low;omega)
     clear * - span charge low hy no mn hn weak hh
     lia
 have up:32≤τ:=by clear * - big dv;lia
 have more: -4≤8*a+20*ρ-8*τ:=by clear * - d low;lia
 have tied72:8*a+20*ρ-8*τ= -4→a≤H+1:=by clear * - tt hy pol up ha;lia
 have ax78:=f.az (by clear * - jl;omega)
 have sx78:=f.sz (by clear * - jl;omega)
 have rx78:=f.rz (by clear * - jl;omega)
 have px78:=pole.2
 clear * - tt dv ax78 sx78 rx78 px78 pay up more ha mh pol weak hn mn hy cc68 tied72
 by_cases near72:8*a+20*ρ-8*τ= -4
 · have h72:=tied72 near72
   have cut:a≤5∨6≤a:=by lia
   clear * - tt dv ax78 sx78 rx78 px78 pay cut h72 near72 up weak hn mn hy cc68
   rcases cut with h|h <;> rcases cc68 with c|c|c|c|c <;> lia
 have ge72:0≤8*a+20*ρ-8*τ:=by lia
 clear * - up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> lia
theorem uBYE {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)+(if 1≤a then 38998 else 0)≤513600*(8*a+20*ρ-8*τ)+145607*H-254407*a-129279*y-16872*τ+90477*max 0 (τ-32)+0*φ+154509*i+942506*m+1640000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;lia
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   by_cases h:8*a+20*ρ=0
   · have aa:a=0:=by clear * - ha h pol;omega
     clear * - h aa hn mn mh;omega
   have ge:4≤8*a+20*ρ:=by clear * - d h;omega
   clear * - ge pol mh hn mn;omega
 have big:8≤τ:=by clear * - dv ht zero;lia
 rw [ite_eq_left (by clear * - big;lia:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;lia
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol68 pole (by clear * - d;omega)
 by_cases low:8*a+20*ρ-8*τ= 0
 · have hard:=s.hard (by clear * - jl;omega) big (by clear * - low;omega)
   have hh:=(pos low).1 (by clear * - big;omega)
   have up:32≤τ:=by clear * - big dv;lia
   have az:=f.az (by clear * - jl;omega)
   have rz:=f.rz (by clear * - jl;omega)
   have sz:=f.sz (by clear * - jl;omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (sub_nonneg.mpr up)]
   by_contra! no
   have ao:a%2=1:=by clear * - az hy low dv;lia
   have ip:1 ≤ i :=pay (by clear * - ha ao;omega) (by clear * - hh ha;omega) big
   have hi:H-a≤9:=by
    by_contra! large
    have jet:a<2∨2*a<τ:=by
     by_contra! bad
     obtain ⟨aa,bb⟩:=bad
     have q:3≤t+root1 (a+y+ρ-2*τ) t:=by
      unfold root1
      clear * - low hy tt aa bb large
      omega
     rcases hard.plus (by omega) aa (by clear * - tt aa large hy; omega) q with lo|⟨hh,_⟩ <;> omega
    clear * - no low weak hy ip mn up cc68 tt hh ha large jet
    rcases jet with jet|jet <;> rcases cc68 with c|c|c|c|c <;> lia
   have ab:a≤H-a+9:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> lia
   have ts:τ=32∨τ=64:=by clear * - no low weak hy ip mn hh up dv ab;lia
   rcases ts with rfl|rfl
   · have span:a=7∨a=17:=by clear * - az hy low ha ab hi;lia
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> lia
   · have span:a=9:=by clear * - az hy low ha ab no ip mn weak;omega
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     lia
 have up:32≤τ:=by clear * - big dv;lia
 have more: 4≤8*a+20*ρ-8*τ:=by clear * - d low;lia
 have ax78:=f.az (by clear * - jl;omega)
 have sx78:=f.sz (by clear * - jl;omega)
 have rx78:=f.rz (by clear * - jl;omega)
 have px78:=pole.2
 clear * - tt dv ax78 sx78 rx78 px78 pay up more ha mh pol weak hn mn hy cc68
 by_cases near72:8*a+20*ρ-8*τ=4
 · have even78:a%2=0:=by clear * - near72 ax78 hy;omega
   rw [even78,max_eq_right (sub_nonneg.mpr up)]
   have t78:(a+y+ρ-2*τ+t)%4=0:=by clear * - ax78 sx78 rx78;omega
   have cls78:(a-6*τ)%10=8:=by clear * - near72 even78;omega
   clear * - near72 cc68 hy hn mn up mh tt t78 cls78 dv
   rcases cc68 with c|c|c|⟨c,d78⟩|c
   · omega
   · omega
   · omega
   · have cases78:a≤6*τ-12 ∨ a=6*τ-2 ∨ a=6*τ+8:=by clear * - cls78 near72 d78;omega
     rcases cases78 with low78|eq78|eq78
     · clear * - near72 low78 c up hy hn mn
       omega
     · have ord78:ρ=1-2*τ:=by clear * - eq78 near72;omega
       have lo78:10*τ-7≤H:=by clear * - ord78 eq78 hy tt t78 c near72 dv;omega
       clear * - up hy near72 hn mn eq78 lo78
       omega
     · have ord78:ρ= -3-2*τ:=by clear * - eq78 near72;omega
       have lo78:10*τ+11≤H:=by clear * - ord78 eq78 hy tt t78 c near72 dv;omega
       clear * - up hy near72 hn mn eq78 lo78
       omega
   · omega
 have ge72:8≤8*a+20*ρ-8*τ:=by lia
 clear * - tt dv ax78 sx78 rx78 px78 pay up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> lia
theorem uBYF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤513600*(8*a+20*ρ-8*τ)+145607*H-254407*a-129279*y-16872*τ+90477*max 0 (τ-32)+0*φ-3960105+1640000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 grind -ring (liaSteps:=2500)
private theorem zeroOuter78 {a H ρ y t:ℤ} (ha:0≤a) (tt:2*t=a+H+y) (mh:0≤H)
 (yl:0≤y) (yh:y≤1) (d:0≤8*a+20*ρ-8*0)
 (pol:a≤8*a+20*ρ-8*0+3*y ∨ 4*a≤8*a+20*ρ-8*0+4*H)
 (z0:8*a+20*ρ-8*0=0→a=0)
 (az:(a+y+ρ-2*0)%2=0) (sz:t%2=0)
 (pole:Pole72 a H ρ 0):
 (771695*(a%2)≤513600*(8*a+20*ρ)+145607*H-254407*a-129279*y) ∧
 (771695*(a%2)≤510940*(8*a+20*ρ)+136400*H-223920*a+198543*y):=by
 have bound78:4*a≤4*(8*a+20*ρ)+45:=by
   have pp:=pole.2
   clear * - pp mh d;omega
 by_cases large78:8≤8*a+20*ρ
 · clear * - bound78 large78 pol mh yl yh
   rcases pol with p|p <;> constructor <;> omega
 have ds:8*a+20*ρ=0 ∨ 8*a+20*ρ=4:=by clear * - d large78;omega
 rcases ds with h|h
 · have aa:a=0:=z0 (by clear * - h;omega)
   have yy:y=0:=by clear * - aa h az yl yh;omega
   clear * - aa yy mh h;constructor <;> omega
 have cases78:a=3 ∨ a=8 ∨ a=13:=by clear * - h ha bound78;omega
 rcases cases78 with e|e|e
 · clear * - h e mh yh yl;constructor <;> omega
 · have hh:7≤H:=by clear * - e h pol yh;omega
   clear * - e h hh yh yl;constructor <;> omega
 · have yy:y=0:=by clear * - e h az yl yh;omega
   have hh:14≤H:=by clear * - e h yy tt sz pol;omega
   clear * - e h yy hh;constructor <;> omega
theorem uBYG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤513600*(8*a+20*ρ-8*τ)+145607*H-254407*a-129279*y-16872*τ+90477*max 0 (τ-32)+0*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 by_cases zero:τ=0
 · subst τ
   have zero78:=zeroOuter78 ha tt mh yl yh d pol (fun e=>ext0 e rfl) az sz pole
   simpa only [mul_zero,zero_mul,sub_zero,add_zero,show max (0:ℤ) (0-32)=0 by decide] using zero78.1
 have big:32≤τ:=by clear * - dv ht zero;omega
 have sy:=yu (by clear * - big;omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol sy big;omega
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl yl yh pol68 pole (by clear * - d;omega)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 rw[max_eq_right (by clear * - big;omega:0≤τ-32)]
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_contra! no
 have dd:8*a+20*ρ-8*τ=0∨8*a+20*ρ-8*τ=4:=by
  have even72:a%2=1→1≤H:=by clear * - tt sy mh;omega
  clear * - tt dv az sz rz ha no d weak big pol sy mh cc68 even72
  by_cases e:8*a+20*ρ-8*τ=8
  · have cut:a≤7 ∨ a=8 ∨ 9≤a:=by omega
    rcases cut with h|h|h <;> rcases cc68 with c|c|c|c|c <;> lia
  rcases cc68 with c|c|c|c|c <;> lia
 have hi:H-a≤19:=by
  have phase70:8*a+20*ρ-8*τ=0→a%2=0:=by
   intro de
   clear * - az sy de dv;omega
  by_contra! large
  have jet:a<3∨2*a<τ:=by
   by_contra! bad
   obtain ⟨aa,bb⟩:=bad
   have step:=s.law64 (by omega) (by omega)
   apply step.stop3 (by omega) (by clear * - aa dd sy big;omega)
    (by clear * - aa dd sy big large;omega)
    (by clear * - dd sy aa;omega) (by clear * - dd sy;omega) _ (by clear * - tt aa sy large;omega) _
   ·unfold ufA
    clear * - tt aa sy dd big large
    omega
   ·unfold root1
    clear * - tt aa sy dd bb large
    omega
  clear * - dd big no weak cc68 sy phase70 ha large jet
  rcases jet with jet|jet <;> rcases cc68 with c|c|c|c|c <;> lia
 have lo: -4≤H-a:=by clear * - dd pol sy mh;omega
 have ab:4*a≤8*a+20*ρ-8*τ ∨ 2*a≤2*(H-a)+(8*a+20*ρ-8*τ)+4:=by
  by_cases cut:4*a≤8*a+20*ρ-8*τ
  · exact Or.inl cut
  right
  have q:=law.cap (by clear * - jl;omega) (by clear * - dd ha sy big;omega)
    (by clear * - dd ha sy big lo;omega) (by clear * - cut sy;omega)
  unfold ufA at q
  clear * - dd tt ha big hi sy q
  omega
 rcases dd with de|de
 · have hH:=(pos (by clear * - big;omega) de).1
   have pat:(τ-a)%10=0:=by clear * - az sy de dv;omega
   have low:τ≤96:=by clear * - dv big pat no weak de hH ab sy;omega
   have ts:τ=32∨τ=64∨τ=96:=by clear * - low dv big;omega
   rcases ts with rfl|rfl|rfl
   · have rest:a=2∧ρ=12∧(t=2∨t=6):=by
      have small:a≤12:=by
       by_contra! high78
       have strong78:22≤a:=by clear * - pat high78;omega
       apply law.stop3 (by clear * - jl;omega) (by clear * - de sy ha;omega)
        (by clear * - de sy ha hH;omega) (by clear * - de sy strong78;omega)
        (by clear * - de sy;omega) _ (by clear * - tt hH strong78 sy;omega) _
       · unfold ufA
         clear * - de tt sy strong78 hH
         omega
       · unfold root1
         clear * - de tt sy strong78 hH
         omega
      have vals:a=2∨a=12:=by clear * - pat ha small;omega
      clear * - vals hH no weak de ab sy hrz tt sz
      rcases vals with rfl|rfl <;> lia
     obtain ⟨rfl,rfl,small|large⟩:=rest
     · exact ext2 de (by omega) (by omega) (by omega) rfl rfl
     · subst t;subst y
       have paid:=law.three jl
       norm_num[fee64,ufA,root2,root1] at paid
       clear * - paid no tt
       omega
   · have sm:a=4:=by clear * - ha pat no weak de ab sy hH;omega
     clear * - hH no weak de ab hrz sy tt sz sm
     subst a
     omega
   · clear * - ha hH pat no weak de ab hrz sy tt sz
     lia
 · have pat:(τ-a-7)%10=0:=by clear * - az sy de dv;omega
   have ts:τ=32∨τ=64:=by clear * - de big dv lo no weak ab pol sy mh;omega
   clear * - de ts pat ha tt sy pol hrz no weak ab
   rcases ts with rfl|rfl <;> lia
def mix15:Mix:=⟨513600,145607,-254407,-129279,-16872,90477,0⟩
theorem node15 {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m) (cap:k≤3) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 uka.den*(a%2)+uka.pen k a ≤
 mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+uka.node k+(uka.i*i+uka.m*m)+1640000*y:=by
 subst h
 interval_cases k
 ·have c:=uBYC row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBYD row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBYE row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];lia
 ·have hi:=row.nn;have hm:=row.mn;have c:=uBYF row dv jl pole;simp[uka,mix15,Rate.pen,Rate.node,Mix.eval];lia

theorem uCdT {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 uka.den*(a%2) ≤ mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=uBYG s dv jl pole
 simp only[uka,mix15,Mix.eval]
 omega
theorem cost15 {W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (narrow:3*Yn≤S+4550) (source:8*U+128≤S)
 (data:uka.den*den+uka.e*E ≤
 mix15.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (uka.z*n0+uka.o*n1-uka.v*v)+(uka.i*i+uka.m*m)+1640000*Yn):
 Rate.paid uka 4116151 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only [mix15,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow,source]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaFifteen62

section ProofsBetaLocal64high32L4
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem uBdJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤510940*(8*a+20*ρ-8*τ)+136400*H-223920*a+198543*y-28630*τ+54450*max 0 (τ-32)+7335158+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by clear * - jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear * - ha tt hn mn mh d pol hrz az sz hru
   lia
 have big:32≤τ:=by clear * - dv ht zero;lia
 rw[max_eq_right (by clear * - big;lia:0≤τ-32)]
 rw[ite_eq_left (by clear * - big;lia:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;lia
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol68 pole (by clear * - d;omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    lia
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    lia
   have compact64:4*a≤τ+4:=by clear * - ha pol mh big de hy tt stopB;lia
   have pattern64:(τ-a-4)%10=0:=by clear * - az hy de dv;lia
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have par78:a%2=0:=by clear * - pattern64 dv;omega
   have top:τ≤143:=by clear * - no hy de hn mn compact64 par78 ha pol;omega
   have branches:τ=32∨τ=64∨τ=96∨τ=128:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl <;>
    (first | (clear * - no hy de hn mn compact64 par78 ha pattern64 pol;omega) | omega)
 have ge8:-8≤8*a+20*ρ-8*τ:=by clear * - de d;lia
 clear * - ha hn mn mh ge8 big hy pol cc68
 lia
theorem uBdK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤510940*(8*a+20*ρ-8*τ)+136400*H-223920*a+198543*y-28630*τ+54450*max 0 (τ-32)+3646831+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by clear * - jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;lia
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru ex first0
   by_cases neg:8*a+20*ρ= -4
   ·have aa:a=7:=by clear * - ha neg az pol;lia
    subst a
    lia
   ·have ge0:0≤8*a+20*ρ:=by clear * - d ex neg;lia
    clear * - ha hn mn mh ge0 pol
    lia
 have big:32≤τ:=by clear * - dv ht zero;lia
 rw[max_eq_right (by clear * - big;lia:0≤τ-32)]
 rw[ite_eq_left (by clear * - big;lia:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;lia
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol68 pole (by clear * - d;omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2≤a→1≤ i:=fun aa=>s.one rfl aa (by clear * - hH aa;omega) (by clear * - big;omega)
   have steps:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    lia
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    lia
   have cp:2≤a→4*(ufA a ρ τ y t-1-t)≤4:=by
    intro aa
    have b:=steps.cap (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega) (by clear * - de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear * - b;lia
   have tip:2≤a→3*a≤2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (by clear * - aa hH tt hy;omega)
    clear * - de aa b big hy st tt hH
    lia
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by clear * - jl;omega)
   simp only [root1] at odd
   have more:=hard.more (by clear * - jl;omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;lia
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;lia
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;lia
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;lia
   clear * - odd ha hn mn tt mh de dv big hy hH hru stopB tip more pay compact64 pattern64
   by_contra! no
   have top:τ≤191:=by clear * - ha hn mn mh de big hy hH no compact64 pattern64 tip tt;lia
   have branches:τ=32∨τ=64∨τ=96∨τ=128∨τ=160:=by clear * - big dv top;lia
   rcases branches with rfl|rfl|rfl|rfl|rfl
   · have pick64:a=1:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl; omega
   · have pick64:a=3∨a=13:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl <;> lia
   · have pick64:a=5∨a=15∨a=25:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl <;> omega
   · have pick64:a=7∨a=17∨a=27:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl <;> lia
   · have pick64:a=9∨a=19∨a=29∨a=39:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl|rfl <;> lia

 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - de d;lia
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru bad cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;> lia
   have branches:τ=32∨τ=64:=by clear * - big dv top;lia
   have even68:a%2=0:=by clear * - az de hy;lia
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases branches with rfl|rfl <;> rcases cc68 with c|c|c|c|c <;> lia
 have ge16:0≤8*a+20*ρ-8*τ:=by clear * - de ge12;lia
 clear * - ha hn mn mh ge16 big hy pol cc68
 lia
theorem uBdL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771695*(a%2)+(if 1≤a then 38998 else 0)≤510940*(8*a+20*ρ-8*τ)+136400*H-223920*a+198543*y-28630*τ+54450*max 0 (τ-32)+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by clear * - jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   lia
 have big:32≤τ:=by clear * - dv ht zero;lia
 rw[max_eq_right (by clear * - big;lia:0≤τ-32)]
 rw[ite_eq_left (by clear * - big;lia:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;lia
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol68 pole (by clear * - d;omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by clear * - big;omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by clear * - hH aa;omega) (by clear * - big;omega)
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by clear * - jl;omega)
   have invalid:5≤a→3*a≥2*t+3→a+y+ρ-2*τ≤ -5→False:=by
    intro aa double neg
    have impossible:=hard.tip (by clear * - jl;omega) aa double neg
    lia
   have odd:=hard.odd (by clear * - jl;omega)
   simp only [root1] at plus odd
   have more:=hard.more (by clear * - jl;omega)
   have higher:=hard.higher (by clear * - jl;omega)
   simp only [root2,root1] at more higher
   have small:2*a≤τ:=by clear * - de ha hH big tt hy plus;lia
   have residue:(τ-a-5)%10=0:=by clear * - de az hy dv;lia
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt higher;lia
   have pattern64:(τ-a-5)%10=0:=by clear * - az hy de dv;lia
   clear * - ha hn mn tt mh de dv big hy hH hru more higher pay invalid compact64 pattern64
   by_contra! no
   have top:τ≤159:=by
    by_contra! large
    have rise73 : a≤4 ∨ 2*a≤H+3 := by
     clear * - invalid de compact64 hy tt large
     by_contra! outside
     exact invalid (by omega) (by omega) (by omega)
    clear * - ha hn mn mh de big hy hH no compact64 pay large rise73
    lia
   have branches:τ=32∨τ=64∨τ=96∨τ=128:=by clear * - big dv top;lia
   rcases branches with rfl|rfl|rfl|rfl
   · have pick64:a=7:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl; lia
   · have pick64:a=9:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl; omega
   · have pick64:a=1∨a=11∨a=21:=by clear * - ha compact64 pattern64;lia
     obtain rfl|rfl|rfl:=pick64
     · lia
     · have fix:t=14:=by clear * - hn mn hH pay no hru de tt hy;lia
       exact invalid (by decide) (by omega) (by clear * - de hy;omega)
     · omega
   · have pick64:a=3∨a=13∨a=23∨a=33:=by clear * - ha compact64 pattern64;lia
     rcases pick64 with rfl|rfl|rfl|rfl <;> omega

 have ge20:4≤8*a+20*ρ-8*τ:=by clear * - de d;lia
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;> lia
   have branches:τ=32∨τ=64:=by clear * - big dv top;lia
   have even68:a%2=0:=by clear * - az de hy;lia
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases cc68 with c|c|c|c|c <;> lia
 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;lia
 clear * - ha hn mn mh ge24 big hy pol cc68
 lia
theorem uBdM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤510940*(8*a+20*ρ-8*τ)+136400*H-223920*a+198543*y-28630*τ+54450*max 0 (τ-32)-3960105:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (by clear * - jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 lia
theorem uBdN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤510940*(8*a+20*ρ-8*τ)+136400*H-223920*a+198543*y-28630*τ+54450*max 0 (τ-32):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by clear * - jl;omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have zero78:=zeroOuter78 ha tt mh yl yh d pol (fun e=>ext0 e rfl) az sz pole
   simpa only [mul_zero,zero_mul,sub_zero,add_zero,show max (0:ℤ) (0-32)=0 by decide] using zero78.2
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by clear * - big;omega:0≤τ-32)]
 have hy:=yu (by clear * - big;omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl (by clear * - hy;omega) (by clear * - hy;omega) pol68 pole (by clear * - d;omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by clear * - big;omega) de
   have ex:3≤a→a≠H:=fun aa eq=>ext1 de eq (by clear * - jl;omega) (by clear * - jl;omega) (by clear * - big;omega) aa
   have ex2:τ=32→a=2→a≠H:=fun et aa eq=>ext2 de eq (by clear * - jl;omega) (by clear * - jl;omega) et aa
   have steps:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-0)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru stopB ex ex2 compact64 pattern64
   by_contra! no
   have par78:a%2=0:=by clear * - pattern64 dv;omega
   have div4:(3*a-t)%8=0:=by clear * - hru hy de;omega
   have hi4:4*a≤τ:=by clear * - compact64 par78 dv;omega
   have near:t=a ∨ t=a+4:=by
    have cap:t≤a+5:=by clear * - hi4 tt no de hy par78 big;omega
    clear * - cap div4 tt hH hy par78;omega
   rcases near with h|h
   · have small:a≤2:=by clear * - h tt hy ex;omega
     have z:a=0:=by clear * - small ha h div4;omega
     clear * - z no hy de dv big par78 hH pattern64;omega
   · have aa:2≤a:=by clear * - h div4 ha;omega
     have top:=stopB aa (by clear * - h aa;omega)
     have tight:38*a≤8*τ-85:=by clear * - top h hy de;omega
     have short:τ=32:=by clear * - tight dv big h no tt hy de par78;omega
     clear * - short pattern64 h tt hy de no par78 aa tight;omega
 have ge20:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold ufA
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha pol mh big de hy tt stopB;omega
   have pattern64:(τ-a-7)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have top:τ≤95:=by clear * - tt hru stopB ha hn mn mh de big hy pol no compact64 pattern64;lia
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   rcases branches with rfl|rfl
   · have pick64:a=5:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl; lia
   · have pick64:a=7∨a=17:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega

 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;omega
 clear * - ha hn mn mh ge24 big hy pol cc68
 lia
theorem uBZ9 {h:ℤ} {l:ℕ} (level:h=32) (jl:l=4):
 u9R ⟨510940,136400,-223920,198543,-28630,54450,0⟩ uka h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 have bonus68:max 0 (τ-32)≤ucQ 32 τ:=by unfold ucQ;split_ifs <;>lia
 interval_cases k
 ·have c:=uBdJ row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBdK row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBdL row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBdM row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBdN row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
theorem uChq {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),u9R p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=4):
 Rate.paid uka 4116151 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBZ9 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal64high32L4

section ProofsBetaLocal64u3x64hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
private theorem uAH2 {a ρ τ y t φ r:ℤ} (big:8≤τ)
 (ha:0≤a) (ht:0≤t) (y0:0≤y) (y1:y≤1) (d:-12≤8*a+20*ρ-8*τ)
 (ff:fee64 r t (ufA a ρ τ y t)≤φ):
  -r-1≤φ∨2*φ≥t-r-2:=by
 have z:=show 0≤ufA a ρ τ y t by unfold ufA;lia
 unfold fee64 at ff
 lia
theorem uBjn {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤512601*(8*a+20*ρ-8*τ)+155461*H-256269*a+427127*y-15362*τ+244576*φ+7335158+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ
   simp only [lt_irrefl, ↓reduceIte] at hy
   clear * - ha tt hn mn mh d pol hy pl weak
   rcases pol with ⟨_,pol⟩|⟨z,_⟩
   · rcases (show a=0∨a=1∨2≤a by omega) with rfl|rfl|ha2
     · lia
     · rcases (show t=0∨1≤t by omega) with rfl|ht1 <;> lia
     · lia
   · omega
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=uAH2 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl py yy (by clear * - pol hy big d;omega) pole (by clear * - d;omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> lia
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 lia
theorem uBjo {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤512601*(8*a+20*ρ-8*τ)+155461*H-256269*a+427127*y-15362*τ+244576*φ+3646831+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;lia
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have start72:-4≤8*a+20*ρ:=by clear * - pos d;lia
   by_cases tight:8*a+20*ρ= -4
   ·have choices:a=2∨a=7:=by clear * - pol tight ha;lia
    rcases choices with rfl|rfl
    ·clear * - tight hn mn mh weak;lia
    ·have at7:5≤H:=(first (by omega)).1 rfl rfl
     have tall7:9≤H:=by clear * - at7 tight hrz tt;lia
     clear * - tight tall7 weak hn mn;lia
   have good:0≤8*a+20*ρ:=by clear * - start72 tight;lia
   have bound73:8*a+20*ρ=0→a≤10:=by clear * - pol;lia
   clear * - good pol hn mn mh weak bound73
   by_cases near73:8*a+20*ρ=0 <;> lia
 have big:64≤τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by clear * - big;lia:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;lia
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;lia
 have py:0≤y:=by clear * - hy;lia
 have yy:y≤1:=by clear * - hy;lia
 have paid:=uAH2 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;lia
 have hh:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl py yy (by clear * - pol hy big d;omega) pole (by clear * - d;omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (by clear * - de;omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold ufA
    clear * - de aa th big hy
    lia
   have claim:=hard.tip (by clear * - jl;omega)
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by clear * - jl;omega)
   unfold root1 at odd
   have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
    clear * - ha tt mh hn mn hy weak no hh big d pol paid st de
    by_cases aa:2≤a
    · by_cases th:3≤t
      · have hst:=st aa th; rcases hh with h|h|h|h|h <;> lia
      · rcases hh with h|h|h|h|h <;> lia
    · rcases hh with h|h|h|h|h <;> lia
   have lowt:3*a≤2*t+4:=by clear * - tt hH de hy ab;lia
   have pat:(τ-a-1)%10=0:=by clear * - de az hy dv;lia
   have right:51*a≤16*τ+94:=by clear * - st de big lowt hy;lia
   have par78:a%2=1:=by clear * - pat dv;omega
   have pay78:2≤a→1≤ i:=fun h=>pay h (by clear * - hH h;omega) (by clear * - big;omega)
   have left:824684*τ≤2571814*a+13357394:=by
    clear * - ha tt hn mn hy no lowt paid de big hH par78 pay78
    rcases paid with h|h <;> omega
   have lim:τ≤1014:=by clear * - left right;omega
   have bands:a-20*(τ/64)= -3 ∨ a-20*(τ/64)= -1 ∨ a-20*(τ/64)= 1 ∨ a-20*(τ/64)= 3:=by
    clear * - left right par78 dv lim big;omega
   rcases bands with band|band|band|band
   · have opts:τ=128:=by
      clear * - left right pat dv big lim band;omega
     rcases opts with rfl
     · have span:a=37:=by clear * - band;omega
       subst a
       have val78:ρ=36:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=58∨t=62:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl|rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
   · have opts:τ=320:=by
      clear * - left right pat dv big lim band;omega
     rcases opts with rfl
     · have span:a=99:=by clear * - band;omega
       subst a
       have val78:ρ=88:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=148∨t=152:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl|rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
   · have opts:τ=192 ∨ τ=512:=by
      clear * - left right pat dv big lim band;omega
     rcases opts with rfl|rfl
     · have span:a=61:=by clear * - band;omega
       subst a
       have val78:ρ=52:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=90:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
     · have span:a=161:=by clear * - band;omega
       subst a
       have val78:ρ=140:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=242:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
   · clear * - left right pat dv big lim band;omega
 have ge8: -4≤8*a+20*ρ-8*τ:=by clear * - d de;lia
 clear * - ha tt mh hn mn hy weak no hh big ge8 pol paid
 rcases hh with h|h|h|h|h <;> lia
theorem uBjp {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)+(if 1≤a then 38998 else 0)≤512601*(8*a+20*ρ-8*τ)+155461*H-256269*a+427127*y-15362*τ+244576*φ+154509*i+942506*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;lia
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have big:64≤τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by clear * - big;lia:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;lia
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;lia
 have py:0≤y:=by clear * - hy;lia
 have yy:y≤1:=by clear * - hy;lia
 have paid:=uAH2 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;lia
 have hh:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl py yy (by clear * - pol hy big d;omega) pole (by clear * - d;omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by clear * - big;omega)
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (by clear * - de;omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    have q:=hard.plus (by clear * - jl;omega) aa th
    unfold root1 at q
    clear * - q aa az sz
    lia
   have charge : a = 0 ∨ 1 ≤ i := by
     by_cases z:a=0
     · exact Or.inl z
     exact Or.inr (pay (by clear * - ha z;omega) (by clear * - ha hH;omega) (by clear * - big;omega))
   have claim:=hard.tip (by clear * - jl;omega)
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by clear * - jl;omega)
   unfold root1 at odd
   have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
    clear * - ha tt mh hn mn hy weak no hh big d pol paid st de
    by_cases aa:2≤a
    · by_cases th:3≤t
      · have hst:=st aa th; rcases hh with h|h|h|h|h <;> lia
      · rcases hh with h|h|h|h|h <;> lia
    · rcases hh with h|h|h|h|h <;> lia
   have lowt:3*a≤2*t+8:=by clear * - tt hH de hy ab;lia
   have pat:(τ-a-5)%10=0:=by clear * - de az hy dv;lia
   have right:51*a≤16*τ+150:=by clear * - st de big lowt hy;lia
   have par78:a%2=1:=by clear * - pat dv;omega
   have pay78:1≤ i:=by clear * - charge par78;omega
   have left:824684*τ≤2571814*a+12001980:=by
    clear * - ha tt hn mn hy no lowt paid de big hH par78 pay78
    rcases paid with h|h <;> omega
   have lim:τ≤1096:=by clear * - left right;omega
   have bands:a-20*(τ/64)= -3 ∨ a-20*(τ/64)= -1 ∨ a-20*(τ/64)= 1 ∨ a-20*(τ/64)= 3:=by
    clear * - left right par78 dv lim big;omega
   rcases bands with band|band|band|band
   · have opts:τ=192:=by
      clear * - left right pat dv big lim band;omega
     rcases opts with rfl
     · have span:a=57:=by clear * - band;omega
       subst a
       have val78:ρ=54:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=88∨t=92:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl|rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
   · have opts:τ=64 ∨ τ=384:=by
      clear * - left right pat dv big lim band;omega
     rcases opts with rfl|rfl
     · have span:a=19:=by clear * - band;omega
       subst a
       have val78:ρ=18:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=30:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
     · have span:a=119:=by clear * - band;omega
       subst a
       have val78:ρ=106:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=178∨t=182:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl|rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
   · have opts:τ=256 ∨ τ=576:=by
      clear * - left right pat dv big lim band;omega
     rcases opts with rfl|rfl
     · have span:a=81:=by clear * - band;omega
       subst a
       have val78:ρ=70:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=120:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
     · have span:a=181:=by clear * - band;omega
       subst a
       have val78:ρ=158:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=268∨t=272:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl|rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
   · have opts:τ=128 ∨ τ=448 ∨ τ=768:=by
      clear * - left right pat dv big lim band;omega
     rcases opts with rfl|rfl|rfl
     · have span:a=43:=by clear * - band;omega
       subst a
       have val78:ρ=34:=by clear * - de;omega
       subst ρ;subst y
       clear * - lowt st odd sz rz;omega
     · have span:a=143:=by clear * - band;omega
       subst a
       have val78:ρ=122:=by clear * - de;omega
       subst ρ;subst y
       clear * - lowt st odd sz rz;omega
     · have span:a=243:=by clear * - band;omega
       subst a
       have val78:ρ=210:=by clear * - de;omega
       subst ρ;subst y
       have times78:t=362:=by clear * - lowt st odd sz rz;omega
       rcases times78 with rfl <;>
        (have hi:=pay (by decide) (by clear * - tt;omega) (by decide)
         clear * - tt hi mn no pl he claim
         omega)
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;lia
 clear * - dv az sz rz ha tt mh hn mn hy weak no hh big ge16 pol paid
 rcases hh with h|h|h|h|h <;> grind -ring (liaSteps:=30000)
theorem uBjq {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤512601*(8*a+20*ρ-8*τ)+155461*H-256269*a+427127*y-15362*τ+244576*φ-3960105:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 have pol:=sim
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=uAH2 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl py yy (by clear * - pol hy big d;omega) pole (by clear * - d;omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> lia
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 lia
theorem uBjr {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771695*(a%2)≤512601*(8*a+20*ρ-8*τ)+155461*H-256269*a+427127*y-15362*τ+244576*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;lia
 by_cases zero:τ=0
 · subst τ
   have az:=f.az (by clear * - jl;omega)
   have sz:=f.sz (by clear * - jl;omega)
   have rz:=f.rz (by clear * - jl;omega)
   have alt72:=pole.2
   have pole:=pole.1
   unfold Pole65 at pole
   by_cases dd:8*a+20*ρ=0
   ·have azero:a=0:=ext0 (by omega) rfl
    subst a
    have rz0:ρ=0:=by lia
    subst ρ
    clear * - pl tt mh yl yh
    by_cases z:H=0
    ·have tq:t=0:=by lia
     subst t;lia
    ·lia
   clear * - dd d ha pole mh pol weak yl yh tt alt72 az sz rz
   by_cases enough:8≤8*a+20*ρ
   ·clear * - enough pol mh weak yl yh pole;lia
   have d4:8*a+20*ρ=4:=by clear * - d dd enough;lia
   rcases pol with sm|sm
   ·have a3:a=3:=by clear * - d4 sm yh ha;lia
    lia
   ·have aa:a≤14:=by clear * - alt72 d4 sm;lia
    have pick:a=3∨a=8∨a=13:=by clear * - aa d4 ha;lia
    clear * - pick sm d4 weak tt yl yh mh az sz rz
    rcases pick with rfl|rfl|rfl <;> lia
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have extra:=s.extra rfl
 have big:64≤τ:=by clear * - dv ht zero;lia
 have hy:=yu (by clear * - big;omega)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;lia
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;lia
 have py:0≤y:=by clear * - hy;lia
 have yy:y≤1:=by clear * - hy;lia
 have paid:=uAH2 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;lia
 have hh:=clip72 s (by clear * - jl;omega) (by clear * - dv big;omega) rfl py yy (by clear * - pol hy big d;omega) pole (by clear * - d;omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by clear * - big;omega) de).1
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold ufA
    clear * - de aa th big hy
    lia
   have par:a%2=0:=by clear * - de az hy dv;lia
   have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
    clear * - ha tt mh hn mn hy weak no hh big d pol paid st de
    by_cases aa:2≤a
    · by_cases th:3≤t
      · have hst:=st aa th; rcases hh with h|h|h|h|h <;> lia
      · rcases hh with h|h|h|h|h <;> lia
    · rcases hh with h|h|h|h|h <;> lia
   have lowt:3*a≤2*t+2:=by clear * - tt hH de hy ab;lia
   have pat:(τ-a-0)%10=0:=by clear * - de az hy dv;lia
   have right:51*a≤16*τ+70:=by clear * - st de big lowt hy;lia
   have par78:a%2=0:=by clear * - pat dv;omega
   have left:824684*τ≤2571814*a+3720660:=by
    clear * - ha tt hn mn hy no lowt paid de big hH par78
    rcases paid with h|h <;> omega
   have lim:τ≤406:=by clear * - left right;omega
   have bound:a=20*(τ/64):=by clear * - left right par78 dv lim big;omega
   clear * - bound left dv big pat;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;lia
 clear * - ha tt mh hn mn hy weak no hh big ge16 pol paid
 rcases hh with h|h|h|h|h <;> lia
theorem uBbo {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 u9R ⟨512601,155461,-256269,427127,-15362,0,244576⟩ uka h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=uBjn row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBjo row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBjp row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBjq row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
 ·have c:=uBjr row dw jl pole;simp [uka,Rate.pen,Rate.node,Mix.eval];lia
theorem uCiI {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),u9R p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 Rate.paid uka 4116151 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBbo level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal64u3x64hi
