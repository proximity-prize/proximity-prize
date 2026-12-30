import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
set_option Elab.async false
set_option linter.all false
section ProofsBetaFifteen62
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem Rle {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512519*(8*a+20*ρ-8*τ)+150236*H-250388*a-209319*y-26413*τ+67000*max 0 (τ-32)+10058*φ+7322290+155522*i+942187*m+1890000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=by clear * - pl;lia
 have az:=f.az (OB jl)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ
   subst y
   by_cases low:8*a+20*ρ= -12
   .have aa:a=1:=by clear * - low OJ ha;lia
    have rr:ρ= -1:=by clear * - low aa;lia
    subst a;subst ρ
    clear * - tt pl mh hn mn
    by_cases hm:H= -1
    .have et:t=0:=by lia
     subst t;lia
    .lia
   clear * - d ha low OJ mh AHd hn mn
   lia
 have Qm:32<=τ:=by clear * - dv ht zero;lia
 rw [ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy Qm;lia
 have K2:=CqB s (OB jl) (OC dv Qm) rfl (OB hy) (OB hy) K6 Qw (OB d)
 rw [max_eq_right (by clear * - Qm;lia:0<=τ-32)]
 by_cases lo:8*a+20*ρ-8*τ= -12
 . have par:a%2=0:=by clear * - az hy dv lo;lia
   clear * - par lo mh OJ hy Qm AHd hn mn K2
   omega
 have ABc:-8<=8*a+20*ρ-8*τ:=by clear * - d lo;lia
 clear * - ABc mh OJ hy Qm AHd hn mn K2
 lia
theorem Rlf {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512519*(8*a+20*ρ-8*τ)+150236*H-250388*a-209319*y-26413*τ+67000*max 0 (τ-32)+10058*φ+3640208+155522*i+942187*m+1890000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have KX:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=by clear * - pl;lia
 by_cases zero:τ=0
 . subst τ
   have az:=f.az (OB jl)
   have sz:=f.sz (OB jl)
   have rz:=f.rz (OB jl)
   simp at hy OJ ⊢;subst y
   have z0:8*a+20*ρ-8*0≠ -8:=fun e=>by have h:=(pos e).1;lia
   have z1:8*a+20*ρ-8*0= -4→a=7->5<=H:=fun e=>(first e).1 rfl
   clear * - ha hn mn d OJ AHd tt mh az sz rz z0 z1
   by_cases z:8*a+20*ρ= -4<;>omega
 have Qm:8<=τ:=by clear * - dv ht zero;lia
 rw [ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy Qm;lia
 have K2:=CqB s (OB jl) (OC dv Qm) rfl (OB hy) (OB hy) K6 Qw (OB d)
 by_cases low:8*a+20*ρ-8*τ= -8
 . have AJO:=s.AJO (OB jl) Qm (OB low)
   have hh:=(pos low).2
   have up:32<=τ:=by clear * - Qm dv;lia
   have az:=f.az (OB jl)
   have rz:=f.rz (OB jl)
   have sz:=f.sz (OB jl)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
   have AYb:=AJO.AYb jl
   unfold BbH AIO at AYb
   rw[max_eq_right (sub_nonneg.mpr up)]
   by_contra! no
   have hi:H-a<=11:=by
    have L7:64<=τ \/a<=11 \/21<=a:=by
     have phase:τ=32\/64<=τ:=by clear * - dv up;lia
     rcases phase with rfl|h
     .clear * - az hy low;lia
     .exact Or.inl h
    have JqI:H-a<=11\/13<=H-a:=by clear * - tt hy;lia
    by_contra! ZU
    have oI:a<2\/2*a<τ\/1<=m:=by
     by_contra! KG
     obtain ⟨aa,bb,mm⟩:=KG
     have q:3<=t+AIO (a+y+ρ-2*τ) t:=by
      unfold AIO
      clear * - low hy tt aa bb ZU
      omega
     rcases AJO.plus (by omega) aa (OE tt aa ZU hy) q with lo|⟨_,hm⟩<;>omega
    have O1:13<=H-a:=OC JqI ZU
    have small:a<=11\/64<=τ\/21<=a:=OB L7
    clear * - no low AHd hy hn mn up K2 small O1 oI
    rcases K2 with c|c|c|c|c<;>omega
   have ab:a<=H-a+5:=by
    clear * - low hh hi ha hy up K2
    rcases K2 with c|c|c|c|c<;>lia
   have ts:τ=32\/τ=64\/τ=96:=by clear * - no low AHd hy hn mn hh up dv ab;lia
   have odd:=AJO.odd (OB jl)
   unfold AIO at odd
   rcases ts with rfl|rfl|rfl
   . have span:a=1\/a=11:=by clear * - az hy low ha ab hi;lia
     clear * - span odd AYb low tt hy no hn mn AHd ab hh hrz KX
     rcases span with rfl|rfl<;>lia
   . have span:a=3:=by clear * - az hy low ha ab no hn mn AHd;omega
     clear * - span AYb low tt hy no hn mn AHd hh hrz KX
     lia
   . have span:a=5:=by clear * - az hy low ha ab no hn mn AHd;omega
     have charge:=AJO.tip (OB jl) (OB span)
       (by clear * - span tt hy low no hn mn AHd;omega) (OD span hy low)
     clear * - span charge low hy no mn hn AHd hh
     lia
 have up:32<=τ:=by clear * - Qm dv;lia
 have ABc: -4<=8*a+20*ρ-8*τ:=by clear * - d low;lia
 have L5:8*a+20*ρ-8*τ= -4→a<=H+1:=by clear * - tt hy OJ up ha;lia
 clear * - up ABc ha mh OJ AHd hn mn hy K2 L5
 by_cases near72:8*a+20*ρ-8*τ= -4
 . have h72:=L5 near72
   have MG:a<=5\/6<=a:=by lia
   clear * - MG h72 near72 up AHd hn mn hy K2
   rcases MG with h|h<;>rcases K2 with c|c|c|c|c<;>lia
 have Kj:0<=8*a+20*ρ-8*τ:=by lia
 clear * - up Kj ha mh OJ AHd hn mn hy K2
 rcases K2 with c|c|c|c|c<;>lia
theorem Rlg {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)+(if 1<=a then 39378 else 0)<=512519*(8*a+20*ρ-8*τ)+150236*H-250388*a-209319*y-26413*τ+67000*max 0 (τ-32)+10058*φ+155522*i+942187*m+1890000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,OJ,pos,tr1,tr2,tr3⟩:=s.d rfl
 have KX:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=by clear * - pl;lia
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=2500)
 have Qm:8<=τ:=by clear * - dv ht zero;lia
 rw [ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy Qm;lia
 have K2:=CqB s (OB jl) (OC dv Qm) rfl (OB hy) (OB hy) K6 Qw (OB d)
 by_cases low:8*a+20*ρ-8*τ=0
 . have AJO:=s.AJO (OB jl) Qm (OB low)
   have hh:=(pos low).1 (OB Qm)
   have up:32<=τ:=by clear * - Qm dv;lia
   have az:=f.az (OB jl)
   have rz:=f.rz (OB jl)
   have sz:=f.sz (OB jl)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
   have AYb:=AJO.AYb jl
   unfold BbH AIO at AYb
   rw[max_eq_right (sub_nonneg.mpr up)]
   by_contra! no
   have ao:a%2=1:=by clear * - az hy low dv;lia
   have ip:1<=i:=KX (OC ha ao) (OC hh ha) Qm
   have hi:H-a<=9:=by
    by_contra! ZU
    have oI:a<2\/2*a<τ:=by
     by_contra! KG
     obtain ⟨aa,bb⟩:=KG
     have q:3<=t+AIO (a+y+ρ-2*τ) t:=by
      unfold AIO
      clear * - low hy tt aa bb ZU
      omega
     rcases AJO.plus (by omega) aa (OE tt aa ZU hy) q with lo|⟨hh,_⟩<;>omega
    clear * - no low AHd hy ip mn up K2 tt hh ha ZU oI
    rcases oI with oI|oI<;>rcases K2 with c|c|c|c|c<;>lia
   have ab:a<=H-a+9:=by
    clear * - low hh hi ha hy up K2
    rcases K2 with c|c|c|c|c<;>lia
   have ts:τ=32\/τ=64:=by clear * - no low AHd hy ip mn hh up dv ab;lia
   rcases ts with rfl|rfl
   . have span:a=7\/a=17:=by clear * - az hy low ha ab hi;lia
     clear * - span AYb low tt hy no hn mn AHd ab hh hrz KX
     rcases span with rfl|rfl<;>lia
   . have span:a=9:=by clear * - az hy low ha ab no ip mn AHd;omega
     clear * - span AYb low tt hy no hn mn AHd ab hh hrz KX
     lia
 have up:32<=τ:=by clear * - Qm dv;lia
 have ABc: 4<=8*a+20*ρ-8*τ:=by clear * - d low;lia
 clear * - up ABc ha mh OJ AHd hn mn hy K2
 by_cases near72:8*a+20*ρ-8*τ=4
 . have MG:a<=3 \/a=4 \/5<=a:=by lia
   rcases MG with h|h|h<;>rcases K2 with c|c|c|c|c<;>omega
 have Kj:8<=8*a+20*ρ-8*τ:=by lia
 clear * - up Kj ha mh OJ AHd hn mn hy K2
 rcases K2 with c|c|c|c|c<;>lia
theorem Rlh {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512519*(8*a+20*ρ-8*τ)+150236*H-250388*a-209319*y-26413*τ+67000*max 0 (τ-32)+10058*φ-3965147+1890000*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=OB pl
 grind -ring (liaSteps:=2500)
theorem Rli {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512519*(8*a+20*ρ-8*τ)+150236*H-250388*a-209319*y-26413*τ+67000*max 0 (τ-32)+10058*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,AwT,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=OB pl
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 by_cases zero:τ=0
 . subst τ
   have GY8:=Qw.2
   have Qw:=Qw.1
   unfold EX9 at Qw
   by_cases dd:8*a+20*ρ=0
   .have ItT:a=0:=AwT (by omega) rfl
    subst a
    have LP:ρ=0:=by omega
    subst ρ
    clear * - pl tt mh yl yh sz
    by_cases z:H=0
    .have tq:t=0:=by omega
     subst t;omega
    .omega
   have ep:ρ<0->ubQ.DY2 a H ρ y:=(s.FJ1 rfl).2 rfl
   unfold ubQ.DY2 at ep
   clear * - dd d ha Qw mh OJ AHd yl yh GY8 ep tt az sz rz pl
   by_cases A4H:8<=8*a+20*ρ
   .omega
   have d4:8*a+20*ρ=4:=OD d dd A4H
   rcases OJ with sm|sm
   .have a3:a=3:=OE d4 sm yh ha
    lia
   .omega
 have Qm:32<=τ:=OD dv ht zero
 have sy:=yu (OB Qm)
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=OD OJ sy Qm
 have K2:=CqB s (OB jl) (OC dv Qm) rfl yl yh K6 Qw (OB d)
 have ZI:=s.A9G (OB jl) (OB Qm)
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-32)]
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 by_contra! no
 have dd:8*a+20*ρ-8*τ=0\/8*a+20*ρ-8*τ=4:=by
  have LC:a%2=1->1<=H:=OD tt sy mh
  clear * - no d AHd Qm OJ sy mh K2 LC
  by_cases e:8*a+20*ρ-8*τ=8
  . have MG:a<=7 \/a=8 \/9<=a:=by omega
    rcases MG with h|h|h<;>rcases K2 with c|c|c|c|c<;>lia
  rcases K2 with c|c|c|c|c<;>lia
 have hi:H-a<=19:=by
  have L8:8*a+20*ρ-8*τ=0→a%2=0:=by
   intro de
   exact OE az sy de dv
  by_contra! ZU
  have oI:a<3\/2*a<τ:=by
   by_contra! KG
   obtain ⟨aa,bb⟩:=KG
   have step:=s.A9G (by omega) (by omega)
   apply step.Cym (by omega) (OE aa dd sy Qm)
    (by clear * - aa dd sy Qm ZU;omega)
    (OD dd sy aa) (OC dd sy) _ (OE tt aa sy ZU) _
   .unfold ufA
    clear * - tt aa sy dd Qm ZU
    omega
   .unfold AIO
    clear * - tt aa sy dd bb ZU
    omega
  clear * - dd Qm no AHd K2 sy L8 ha ZU oI
  rcases oI with oI|oI<;>rcases K2 with c|c|c|c|c<;>lia
 have lo: -4<=H-a:=OE dd OJ sy mh
 have ab:4*a<=8*a+20*ρ-8*τ \/2*a<=2*(H-a)+(8*a+20*ρ-8*τ)+4:=by
  by_cases MG:4*a<=8*a+20*ρ-8*τ
  . exact Or.inl MG
  right
  have q:=ZI.Kw (OB jl) (OE dd ha sy Qm)
    (by clear * - dd ha sy Qm lo;omega) (OC MG sy)
  unfold ufA at q
  clear * - dd tt ha Qm hi sy q
  omega
 rcases dd with de|de
 . have hH:=(pos (OB Qm) de).1
   have pat:(τ-a)%10=0:=OE az sy de dv
   have low:τ<=96:=by clear * - dv Qm pat no AHd de hH ab sy;omega
   have ts:τ=32\/τ=64\/τ=96:=OD low dv Qm
   rcases ts with rfl|rfl|rfl
   . have ADd:a=2/\ρ=12/\(t=2\/t=6):=by
      have small:a<=12:=by clear * - pat ha no AHd de ab sy hH hrz tt sz;by_cases what:a=22 <;> omega
      have A4W:a=2\/a=12:=OD pat ha small
      clear * - A4W hH no AHd de ab sy hrz tt sz
      rcases A4W with rfl|rfl<;>lia
     obtain ⟨rfl,rfl,small|ZU⟩:=ADd
     . exact ext2 de (by omega) (by omega) (by omega) rfl rfl
     . subst t;subst y
       have RA:=ZI.three jl
       norm_num[AT2,ufA,BbH,AIO] at RA
       clear * - RA no tt
       omega
   . have sm:a=4:=by clear * - ha pat no AHd de ab sy hH;omega
     clear * - hH no AHd de ab hrz sy tt sz sm
     subst a
     omega
   . clear * - ha hH pat no AHd de ab hrz sy tt sz
     lia
 . have pat:(τ-a-7)%10=0:=OE az sy de dv
   have ts:τ=32\/τ=64:=by clear * - de Qm dv lo no AHd ab OJ sy mh;omega
   clear * - de ts pat ha tt sy OJ hrz no AHd ab
   rcases ts with rfl|rfl<;>lia
def EI6:lK:=⟨512519,150236,-250388,-209319,-26413,67000,10058⟩
theorem O2Y {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:YC k l a H ρ τ y t φ i m) (Kw:k<=3) (level:h=32) (dv:h∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 uka.den*(a%2)+uka.pen k a<=
 EI6.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+uka.node k+(uka.i*i+uka.m*m)+1890000*y:=by
 subst h
 interval_cases k
 .have c:=Rle row dv jl Qw;simp[uka,EI6,SK.pen,SK.node,lK.eval];lia
 .have c:=Rlf row dv jl Qw;simp[uka,EI6,SK.pen,SK.node,lK.eval];lia
 .have c:=Rlg row dv jl Qw;simp[uka,EI6,SK.pen,SK.node,lK.eval];lia
 .have hi:=row.nn;have hm:=row.mn;have c:=Rlh row dv jl Qw;simp[uka,EI6,SK.pen,SK.node,lK.eval];lia
theorem SUp {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 uka.den*(a%2)<=EI6.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=Rli s dv jl Qw
 simp only[uka,EI6,lK.eval]
 omega
theorem Oyk {W A R H Ws S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Ws S U C B) (narrow:3*Yn<=S+4550) (source:8*U+128<=S)
 (data:uka.den*den+uka.e*E<=
 EI6.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B+
 (uka.z*n0+uka.o*n1-uka.v*v)+(uka.i*i+uka.m*m)+1890000*Yn):
 SK.RA uka 4115628 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA
 simp only [EI6,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow,source]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaFifteen62
section ProofsBetaLocal64high32L4
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem Roq {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (Qw:Bum a H ρ τ):
 771437*(a%2)<=511059*(8*a+20*ρ-8*τ)+132876*H-221348*a+198543*y-27158*τ+110000*max 0 (τ-32)+7322290+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (OB jl)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (OB jl)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   clear * - ha tt hn mn mh d OJ hrz az sz hru
   lia
 have Qm:32<=τ:=by clear * - dv ht zero;lia
 rw[max_eq_right (by clear * - Qm;lia:0<=τ-32)]
 rw[ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy Qm;lia
 have K2:=CqB s (OB jl) (OC dv Qm) rfl (OB hy) (OB hy) K6 Qw (OB d)
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -12
 . have steps:=s.A9G (OB jl) (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have DQl:2<=a->3<=t→t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have BXA:4*a<=τ+4:=by clear * - ha OJ mh Qm de hy tt DQl;lia
   have BJr:(τ-a-4)%10=0:=by clear * - az hy de dv;lia
   clear * - ha hn mn tt mh de dv Qm hy OJ hru DQl BXA BJr
   by_contra! no
   have top:τ<=95:=by clear * - ha hn mn mh de Qm hy OJ dv BJr no BXA BJr;lia
   have BIa:τ=32\/τ=64:=by clear * - Qm dv top;lia
   rcases BIa with rfl|rfl
   . have K4:a=8:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl;omega
   . have K4:a=0\/a=10:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl|rfl<;>omega
 have ge8:-8<=8*a+20*ρ-8*τ:=by clear * - de d;lia
 clear * - ha hn mn mh ge8 Qm hy OJ K2
 lia
theorem Ror {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (Qw:Bum a H ρ τ):
 771437*(a%2)<=511059*(8*a+20*ρ-8*τ)+132876*H-221348*a+198543*y-27158*τ+110000*max 0 (τ-32)+3640208+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (OB jl)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (OB jl)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;lia
   have FHk:8*a+20*ρ-8*0= -4→a=7->5<=H:=fun eq=>(first eq).1 rfl
   clear * - ha tt hn mn mh d OJ hrz az sz hru ex FHk
   by_cases neg:8*a+20*ρ= -4
   .have aa:a=7:=by clear * - ha neg az OJ;lia
    subst a
    lia
   .have LL:0<=8*a+20*ρ:=by clear * - d ex neg;lia
    clear * - ha hn mn mh LL OJ
    lia
 have Qm:32<=τ:=by clear * - dv ht zero;lia
 rw[max_eq_right (by clear * - Qm;lia:0<=τ-32)]
 rw[ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy Qm;lia
 have K2:=CqB s (OB jl) (OC dv Qm) rfl (OB hy) (OB hy) K6 Qw (OB d)
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have KX:2<=a->1<=i:=fun aa=>s.one rfl aa (OC hH aa) (OB Qm)
   have steps:=s.A9G (OB jl) (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have DQl:2<=a->3<=t→t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have cp:2<=a->4*(ufA a ρ τ y t-1-t)<=4:=by
    intro aa
    have b:=steps.Kw (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ) (OD de aa hy)
    rw[de,hy] at b
    rw[hy];clear * - b;lia
   have tip:2<=a->3*a<=2*t+4:=by
    intro aa
    have b:=cp aa
    unfold ufA at b
    have st:=stop aa (OE aa hH tt hy)
    clear * - de aa b Qm hy st tt hH
    lia
   have AJO:=s.AJO (OB jl) (OB Qm) (Or.inl ⟨rfl,de⟩)
   have odd:=AJO.odd (OB jl)
   simp only [AIO] at odd
   have ABc:=AJO.ABc (OB jl)
   simp only [BbH,AIO] at ABc
   have small:2*a<=τ:=by clear * - de ha hH Qm tt hy stop;lia
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;lia
   have BXA:4*a<=τ+4:=by clear * - ha hH mh Qm de hy tt DQl;lia
   have BJr:(τ-a-1)%10=0:=by clear * - az hy de dv;lia
   clear * - ha hn mn tt mh de dv Qm hy hH hru DQl tip ABc KX BXA BJr
   by_contra! no
   have top:τ<=191:=by clear * - ha hn mn mh de Qm hy hH no BXA BJr tip tt;lia
   have BIa:τ=32\/τ=64\/τ=96\/τ=128\/τ=160:=by clear * - Qm dv top;lia
   rcases BIa with rfl|rfl|rfl|rfl|rfl
   . have K4:a=1:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl;omega
   . have K4:a=3\/a=13:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl|rfl<;>lia
   . have K4:a=5\/a=15\/a=25:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl|rfl|rfl<;>lia
   . have K4:a=7\/a=17\/a=27:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl|rfl|rfl<;>lia
   . have K4:a=9\/a=19\/a=29\/a=39:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl|rfl|rfl|rfl<;>lia
 have D69:-4<=8*a+20*ρ-8*τ:=by clear * - de d;lia
 by_cases de:8*a+20*ρ-8*τ= -4
 . have KG:=s.C6l rfl
   clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ hru KG K2
   by_contra! no
   have top:τ<=95:=by clear * - ha hn mn mh de Qm hy OJ no K2;rcases K2 with c|c|c|c|c <;> lia
   have BIa:τ=32\/τ=64:=by clear * - Qm dv top;lia
   have K9:a%2=0:=by clear * - az de hy;lia
   clear * - BIa K9 hn mn mh de hy OJ tt no K2 ha
   rcases K2 with c|c|c|c|c<;>omega
 have C1I:0<=8*a+20*ρ-8*τ:=by clear * - de D69;lia
 clear * - ha hn mn mh C1I Qm hy OJ K2
 lia
theorem Ros {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (Qw:Bum a H ρ τ):
 771437*(a%2)+(if 1<=a then 39378 else 0)<=511059*(8*a+20*ρ-8*τ)+132876*H-221348*a+198543*y-27158*τ+110000*max 0 (τ-32)+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (OB jl)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (OB jl)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,OJ,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d OJ hrz az sz hru z0
   lia
 have Qm:32<=τ:=by clear * - dv ht zero;lia
 rw[max_eq_right (by clear * - Qm;lia:0<=τ-32)]
 rw[ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear * - OJ hy Qm;lia
 have K2:=CqB s (OB jl) (OC dv Qm) rfl (OB hy) (OB hy) K6 Qw (OB d)
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact (zero z).elim
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (OB Qm)
   have KX:1<=a->1<=i:=fun aa=>s.two rfl aa (OC hH aa) (OB Qm)
   have AJO:=s.AJO (OB jl) (OB Qm) (Or.inr ⟨rfl,de⟩)
   have plus:=AJO.plus (OB jl)
   have invalid:5<=a->3*a>=2*t+3→a+y+ρ-2*τ<= -5->False:=by
    intro aa CC1 neg
    have impossible:=AJO.tip (OB jl) aa CC1 neg
    lia
   have odd:=AJO.odd (OB jl)
   simp only [AIO] at plus odd
   have ABc:=AJO.ABc (OB jl)
   have higher:=AJO.higher (OB jl)
   simp only [BbH,AIO] at ABc higher
   have small:2*a<=τ:=by clear * - de ha hH Qm tt hy plus;lia
   have residue:(τ-a-5)%10=0:=by clear * - de az hy dv;lia
   have BXA:4*a<=τ+4:=by clear * - ha hH mh Qm de hy tt higher;lia
   have BJr:(τ-a-5)%10=0:=by clear * - az hy de dv;lia
   clear * - ha hn mn tt mh de dv Qm hy hH hru ABc higher KX invalid BXA BJr
   by_contra! no
   have top:τ<=159:=by
    by_contra! ZU
    have Imj:a<=4 \/2*a<=H+3:=by
     clear * - invalid de BXA hy tt ZU
     by_contra! AOM
     exact invalid (by omega) (by omega) (by omega)
    clear * - ha hn mn mh de Qm hy hH no BXA KX ZU Imj
    lia
   have BIa:τ=32\/τ=64\/τ=96\/τ=128:=by clear * - Qm dv top;lia
   rcases BIa with rfl|rfl|rfl|rfl
   . have K4:a=7:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl;omega
   . have K4:a=9:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl;omega
   . have K4:a=1\/a=11\/a=21:=by clear * - ha BXA BJr;lia
     obtain rfl|rfl|rfl:=K4
     . lia
     . have fix:t=14:=by clear * - hn mn hH KX no hru de tt hy;lia
       exact invalid (by decide) (by omega) (OC de hy)
     . omega
   . have K4:a=3\/a=13\/a=23\/a=33:=by clear * - ha BXA BJr;lia
     rcases K4 with rfl|rfl|rfl|rfl<;>omega
 have DIV:4<=8*a+20*ρ-8*τ:=by clear * - de d;lia
 by_cases de:8*a+20*ρ-8*τ=4
 . clear * - ha hn mn tt mh de hrz az sz dv Qm hy OJ hru K2
   by_contra! no
   have top:τ<=95:=by clear * - ha hn mn mh de Qm hy OJ no K2;rcases K2 with c|c|c|c|c <;> lia
   have BIa:τ=32\/τ=64:=by clear * - Qm dv top;lia
   have K9:a%2=0:=by clear * - az de hy;lia
   clear * - BIa K9 hn mn mh de hy OJ tt no K2 ha
   rcases K2 with c|c|c|c|c<;>lia
 have D7A:8<=8*a+20*ρ-8*τ:=by clear * - de DIV;lia
 clear * - ha hn mn mh D7A Qm hy OJ K2
 lia
theorem Rot {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (Qw:Bum a H ρ τ):
 771437*(a%2)<=511059*(8*a+20*ρ-8*τ)+132876*H-221348*a+198543*y-27158*τ+110000*max 0 (τ-32)-3965147:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (OB jl)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 have uz:=f.uz (OB jl)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;lia
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 lia
theorem Rou {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (Qw:Bum a H ρ τ):
 771437*(a%2)<=511059*(8*a+20*ρ-8*τ)+132876*H-221348*a+198543*y-27158*τ+110000*max 0 (τ-32):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (OB jl)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OD az sz rz
 have uz:=f.uz (OB jl)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=OE az sz rz uz
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,AwT,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 . subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>AwT e rfl
   have GY8:=Qw.2
   have Qw:=Qw.1
   unfold EX9 at Qw
   clear * - Qw ha tt mh yl yh d OJ z0 do0 az sz hrz hru GY8
   by_cases near73:8*a+20*ρ=4<;>omega
 have Qm:32<=τ:=OD dv ht zero
 rw[max_eq_right (by clear * - Qm;omega:0<=τ-32)]
 have hy:=yu (OB Qm)
 have K6:a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=OD OJ hy Qm
 have K2:=CqB s (OB jl) (OC dv Qm) rfl (OB hy) (OB hy) K6 Qw (OB d)
 by_cases de:8*a+20*ρ-8*τ=0
 . obtain ⟨hH,ho⟩:=pos (OB Qm) de
   have ex:3<=a→a≠H:=fun aa eq=>ext1 de eq (OB jl) (OB jl) (OB Qm) aa
   have ex2:τ=32→a=2→a≠H:=fun et aa eq=>ext2 de eq (OB jl) (OB jl) et aa
   have steps:=s.A9G (OB jl) (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    omega
   have DQl:2<=a->3<=t→t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    omega
   have BXA:4*a<=τ+4:=by clear * - ha hH mh Qm de hy tt DQl;omega
   have BJr:(τ-a-0)%10=0:=OE az hy de dv
   clear * - ha hn mn tt mh de dv Qm hy hH hru DQl ex ex2 BXA BJr
   by_contra! no
   have top:τ<=255:=by clear * - ha hn mn mh de Qm hy hH dv BJr no BXA BJr;omega
   have BIa:τ=32\/τ=64\/τ=96\/τ=128\/τ=160\/τ=192\/τ=224:=OD Qm dv top
   rcases BIa with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   . have K4:a=2:=OD ha BXA BJr
     rcases K4 with rfl;omega
   . have K4:a=4\/a=14:=OD ha BXA BJr
     rcases K4 with rfl|rfl<;>lia
   . have K4:a=6\/a=16:=OD ha BXA BJr
     rcases K4 with rfl|rfl<;>lia
   . have K4:a=8\/a=18\/a=28:=OD ha BXA BJr
     rcases K4 with rfl|rfl|rfl<;>lia
   . have K4:a=0\/a=10\/a=20\/a=30\/a=40:=OD ha BXA BJr
     rcases K4 with rfl|rfl|rfl|rfl|rfl<;>lia
   . have K4:a=2\/a=12\/a=22\/a=32\/a=42:=OD ha BXA BJr
     rcases K4 with rfl|rfl|rfl|rfl|rfl<;>lia
   . have K4:a=4\/a=14\/a=24\/a=34\/a=44\/a=54:=OD ha BXA BJr
     rcases K4 with rfl|rfl|rfl|rfl|rfl|rfl<;>lia
 have DIV:4<=8*a+20*ρ-8*τ:=OC de d
 by_cases de:8*a+20*ρ-8*τ=4
 . have steps:=s.A9G (OB jl) (OB Qm)
   have stop:2<=a->3<=t→t+(a+y+ρ-2*τ+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.Cym (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    omega
   have DQl:2<=a->3<=t→t+((a+y+ρ-2*τ+t)/2+t)/2<=2:=by
    intro aa th
    by_contra! n
    apply steps.stop (OB jl) (OE de aa Qm hy) (OG de aa Qm hy mh OJ)
      (OD de aa hy) (OC de hy) _ th n
    unfold ufA
    clear * - de aa th Qm hy
    omega
   have BXA:4*a<=τ+4:=by clear * - ha OJ mh Qm de hy tt DQl;omega
   have BJr:(τ-a-7)%10=0:=OE az hy de dv
   clear * - ha hn mn tt mh de dv Qm hy OJ hru DQl BXA BJr
   by_contra! no
   have top:τ<=95:=by clear * - ha hn mn mh de Qm hy OJ no BXA BJr;omega
   have BIa:τ=32\/τ=64:=OD Qm dv top
   rcases BIa with rfl|rfl
   . have K4:a=5:=OD ha BXA BJr
     rcases K4 with rfl;omega
   . have K4:a=7\/a=17:=OD ha BXA BJr
     rcases K4 with rfl|rfl<;>omega
 have D7A:8<=8*a+20*ρ-8*τ:=OC de DIV
 clear * - ha hn mn mh D7A Qm hy OJ K2
 lia
theorem RmC {h:ℤ} {l:ℕ} (level:h=32) (jl:l=4):
 u9R ⟨511059,132876,-221348,198543,-27158,110000,0⟩ uka h l:=by
 intro k a H ρ τ y t φ i m row dv Qw
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 subst h;have dw:=dv
 have AgY:max 0 (τ-32)<=W5 32 τ:=by unfold W5;split_ifs<;>lia
 interval_cases k
 .have c:=Roq row dw jl Qw;simp [uka,SK.pen,SK.node,lK.eval];lia
 .have c:=Ror row dw jl Qw;simp [uka,SK.pen,SK.node,lK.eval];lia
 .have c:=Ros row dw jl Qw;simp [uka,SK.pen,SK.node,lK.eval];lia
 .have c:=Rot row dw jl Qw;simp [uka,SK.pen,SK.node,lK.eval];lia
 .have c:=Rou row dw jl Qw;simp [uka,SK.pen,SK.node,lK.eval];lia
theorem SYc {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),u9R p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=4):
 SK.RA uka 4115628 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (RmC level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaLocal64high32L4
section ProofsBetaLocal64u3x64hi
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
def EVo:SK:=⟨7334537,3640208,3965147,771437,155522,39378,942187⟩
private theorem K8 {a ρ τ y t φ r:ℤ} (Qm:8<=τ)
 (ha:0<=a) (ht:0<=t) (y0:0<=y) (y1:y<=1) (d:-12<=8*a+20*ρ-8*τ)
 (ff:AT2 r t (ufA a ρ τ y t)<=φ):
  -r-1<=φ\/2*φ>=t-r-2:=by
 have z:=show 0<=ufA a ρ τ y t by unfold ufA;lia
 unfold AT2 at ff
 lia
theorem Rsb {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512620*(8*a+20*ρ-8*τ)+155350*H-256310*a+427183*y-15342*τ+245000*φ+7334537+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ
   simp only [lt_irrefl,↓reduceIte] at hy
   clear * - ha tt hn mn mh d OJ hy pl AHd
   rcases OJ with ⟨_,OJ⟩|⟨z,_⟩
   . rcases (show a=0\/a=1\/2<=a by omega) with rfl|rfl|ha2
     . lia
     . rcases (show t=0\/1<=t by omega) with rfl|ht1<;>lia
     . lia
   . omega
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have Qm:64<=τ:=OD dv ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact False.elim (zero z)
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K8 (OB Qm) ha ht0 py yy dd (ZI.three jl)
 simp only [BbH,AIO] at RA
 have RA: -(a+y+ρ-2*τ)-3*t-4<=4*φ \/t-(a+y+ρ-2*τ)-8<=8*φ:=by
  exact OB RA
 have hh:=CqB s (OB jl) (OC dv Qm) rfl py yy (OE OJ hy Qm d) Qw (OB d)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ RA
  rcases hh with h|h|h|h|h<;>lia
 clear * - ha tt mh hn mn hy AHd no Qm d OJ ab RA
 lia
theorem Rsc {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512620*(8*a+20*ρ-8*τ)+155350*H-256310*a+427183*y-15342*τ+245000*φ+3640208+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have KX:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=by clear * - pl;lia
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;lia
 by_cases zero:τ=0
 . subst τ
   simp at hy OJ ⊢;subst y
   have L9:-4<=8*a+20*ρ:=by clear * - pos d;lia
   by_cases AD1:8*a+20*ρ= -4
   .have Fm9:a=2\/a=7:=by clear * - OJ AD1 ha;lia
    rcases Fm9 with rfl|rfl
    .clear * - AD1 hn mn mh AHd;lia
    .have at7:5<=H:=(first (by omega)).1 rfl rfl
     have LI:9<=H:=by clear * - at7 AD1 hrz tt;lia
     clear * - AD1 LI AHd hn mn;lia
   have good:0<=8*a+20*ρ:=by clear * - L9 AD1;lia
   have EXa:8*a+20*ρ=0→a<=10:=by clear * - OJ;lia
   clear * - good OJ hn mn mh AHd EXa
   by_cases near73:8*a+20*ρ=0<;>lia
 have Qm:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact False.elim (zero z)
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=by clear * - tt ha mh hy;lia
 have dd:-12<=8*a+20*ρ-8*τ:=by clear * - d;lia
 have py:0<=y:=by clear * - hy;lia
 have yy:y<=1:=by clear * - hy;lia
 have RA:=K8 (OB Qm) ha ht0 py yy dd (ZI.three jl)
 simp only [BbH,AIO] at RA
 have RA: -(a+y+ρ-2*τ)-3*t-4<=4*φ \/t-(a+y+ρ-2*τ)-8<=8*φ:=by
  clear * - RA;lia
 have hh:=CqB s (OB jl) (OC dv Qm) rfl py yy (OE OJ hy Qm d) Qw (OB d)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= -8
 . have hH:=(pos de).2
   have AJO:=s.AJO (OB jl) (OB Qm) (OB de)
   have st:2<=a->3<=t->3*t+(a+y+ρ-2*τ)<=4:=by
    intro aa th
    by_contra! n
    apply ZI.Cym (OB jl) (OE de aa Qm hy) (by clear * - de aa Qm hy hH;omega)
       (OD de aa hy) (OC de hy) _ th (by unfold AIO;clear * - n az sz;omega)
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have BF5:=AJO.tip (OB jl)
   have he:=AJO.AYb jl
   unfold BbH AIO at he
   have odd:=AJO.odd (OB jl)
   unfold AIO at odd
   have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
    clear * - ha tt mh hn mn hy AHd no hh Qm d OJ RA st de
    by_cases aa:2<=a
    . by_cases th:3<=t
      . have hst:=st aa th;rcases hh with h|h|h|h|h<;>lia
      . rcases hh with h|h|h|h|h<;>lia
    . rcases hh with h|h|h|h|h<;>lia
   have K3:3*a<=2*t+4:=by clear * - tt hH de hy ab;lia
   have K7:155350*H-256310*a+427183*y-15342*τ+245000*φ<1232189:=by
    clear * - no de hn mn
    omega
   have left:320*τ<=1000*a+5800:=by
    rcases RA with h|h<;>linarith only[K7,h,K3,de,tt,hy,Qm,ha]
   have right:51*a<=16*τ+94:=by clear * - st de Qm K3 hy;lia
   have pat:(τ-a-1)%10=0:=by clear * - de az hy dv;lia
   have lim:τ<1088:=by
    rcases RA with h|h<;>linarith only[K7,h,K3,de,tt,hy,Qm,ha,AHd]
   have A4W:τ=64\/τ=128\/τ=192\/τ=256\/τ=320\/τ=384\/τ=448\/τ=512\/τ=576\/τ=640\/τ=704\/τ=768\/τ=832\/τ=896\/τ=960\/τ=1024:=OD dv Qm lim
   rcases A4W with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   . exact OD left right pat
   . have span:a=37:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=54\/t=58\/t=62:=OG K3 K5 de hy sz rz
     rcases wt with rfl|rfl|rfl<;>omega
   . have span:a=61:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=90:=OG K3 K5 de hy sz rz
     rcases wt with rfl<;>omega
   . exact OD left right pat
   . have span:a=99:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=148\/t=152:=OG K3 K5 de hy sz rz
     rcases wt with rfl|rfl<;>omega
   . exact OD left right pat
   . exact OD left right pat
   . have span:a=161:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=242:=OG K3 K5 de hy sz rz
     rcases wt with rfl<;>omega
   . exact OD left right pat
   . have span:a=199:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=300:=OG K3 K5 de hy sz rz
     rcases wt with rfl<;>omega
   . exact OD left right pat
   . exact OD left right pat
   . have span:a=261:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=390:=OG K3 K5 de hy sz rz
     rcases wt with rfl<;>omega
   . exact OD left right pat
   . exact OD left right pat
   . have span:a=323:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     exact OG K3 K5 de hy sz rz
 have ge8: -4<=8*a+20*ρ-8*τ:=by clear * - d de;lia
 clear * - ha tt mh hn mn hy AHd no hh Qm ge8 OJ RA
 rcases hh with h|h|h|h|h<;>lia
theorem Rsd {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)+(if 1<=a then 39378 else 0)<=512620*(8*a+20*ρ-8*τ)+155350*H-256310*a+427183*y-15342*τ+245000*φ+155522*i+942187*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,OJ,pos,tr1,tr2,tr3⟩:=s.d rfl
 have KX:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=by clear * - pl;lia
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have Qm:64<=τ:=by clear * - dv ht zero;lia
 rw[ite_eq_left (by clear * - Qm;lia:0<τ)] at hy
 rcases OJ with ⟨z,_⟩|⟨_,OJ⟩
 . exact False.elim (zero z)
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=by clear * - tt ha mh hy;lia
 have dd:-12<=8*a+20*ρ-8*τ:=by clear * - d;lia
 have py:0<=y:=by clear * - hy;lia
 have yy:y<=1:=by clear * - hy;lia
 have RA:=K8 (OB Qm) ha ht0 py yy dd (ZI.three jl)
 simp only [BbH,AIO] at RA
 have RA: -(a+y+ρ-2*τ)-3*t-4<=4*φ \/t-(a+y+ρ-2*τ)-8<=8*φ:=by
  clear * - RA;lia
 have hh:=CqB s (OB jl) (OC dv Qm) rfl py yy (OE OJ hy Qm d) Qw (OB d)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos de).1 (OB Qm)
   have AJO:=s.AJO (OB jl) (OB Qm) (OB de)
   have st:2<=a->3<=t->3*t+(a+y+ρ-2*τ)<=4:=by
    intro aa th
    have q:=AJO.plus (OB jl) aa th
    unfold AIO at q
    clear * - q aa az sz
    lia
   have charge:a=0 \/1<=i:=by
     by_cases z:a=0
     . exact Or.inl z
     exact Or.inr (KX (OC ha z) (OC ha hH) (OB Qm))
   have BF5:=AJO.tip (OB jl)
   have he:=AJO.AYb jl
   unfold BbH AIO at he
   have odd:=AJO.odd (OB jl)
   unfold AIO at odd
   have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
    clear * - ha tt mh hn mn hy AHd no hh Qm d OJ RA st de
    by_cases aa:2<=a
    . by_cases th:3<=t
      . have hst:=st aa th;rcases hh with h|h|h|h|h<;>lia
      . rcases hh with h|h|h|h|h<;>lia
    . rcases hh with h|h|h|h|h<;>lia
   have K3:3*a<=2*t+2:=by  
    by_cases sm:a<5
    . exact OE tt sm hH hy
    have th:3<=t:=OE sm tt hH hy
    have s3:=st (by omega) th
    by_contra! h
    have c0:=BF5 (by omega) (by omega) (OC s3 th)
    exact OC sm c0
   have K7:155350*H-256310*a+427183*y-15342*τ+245000*φ<810815:=by
    clear * - no de hn mn
    split at no<;>omega
   have left:320*τ<=1000*a+3800:=by
    rcases RA with h|h<;>linarith only[K7,h,K3,de,tt,hy,Qm,ha]
   have right:51*a<=16*τ+70:=by clear * - st de Qm K3 hy;lia
   have pat:(τ-a-5)%10=0:=by clear * - de az hy dv;lia
   have lim:τ<640:=by
    rcases RA with h|h<;>linarith only[K7,h,K3,de,tt,hy,Qm,ha,AHd]
   have A4W:τ=64\/τ=128\/τ=192\/τ=256\/τ=320\/τ=384\/τ=448\/τ=512\/τ=576:=OD dv Qm lim
   rcases A4W with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   . have span:a=19:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=30:=OG K3 K5 de hy sz rz
     rcases wt with rfl<;>omega
   . exact OD left right pat
   . exact OD left right pat
   . have span:a=81:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     exact OG K3 K5 de hy sz rz
   . exact OD left right pat
   . exact OD left right pat
   . exact OD left right pat
   . exact OD left right pat
   . have span:a=181:=OD left right pat
     clear * - span tt hn mn hy AHd no K3 RA hH de st sz pl odd he KX rz BF5
     subst a
     have K5:=st (by decide) (OB K3)
     have wt:t=272:=OG K3 K5 de hy sz rz
     rcases wt with rfl<;>omega
 have C1I: 4<=8*a+20*ρ-8*τ:=by clear * - d de;lia
 by_cases exact4:8*a+20*ρ-8*τ=4
 . have even:a%2=0:=OD hy az exact4
   rw[even] at no
   clear * - ha tt mh hn mn hy AHd no hh Qm exact4 OJ RA
   rcases hh with h|h|h|h|h<;>lia
 have ge8:8<=8*a+20*ρ-8*τ:=OC C1I exact4
 clear * - ha tt mh hn mn hy AHd no hh Qm ge8 OJ RA
 rcases hh with h|h|h|h|h<;>lia
theorem Rse {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512620*(8*a+20*ρ-8*τ)+155350*H-256310*a+427183*y-15342*τ+245000*φ-3965147:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=OB pl
 by_cases zero:τ=0
 . subst τ;grind -ring (liaSteps:=30000)
 have Qm:64<=τ:=OD dv ht zero
 rw[ite_eq_left (by clear * - Qm;omega:0<τ)] at hy
 have OJ:=sim
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=OE tt ha mh hy
 have dd:-12<=8*a+20*ρ-8*τ:=OB d
 have py:0<=y:=OB hy
 have yy:y<=1:=OB hy
 have RA:=K8 (OB Qm) ha ht0 py yy dd (ZI.three jl)
 simp only [BbH,AIO] at RA
 have RA: -(a+y+ρ-2*τ)-3*t-4<=4*φ \/t-(a+y+ρ-2*τ)-8<=8*φ:=by
  exact OB RA
 have hh:=CqB s (OB jl) (OC dv Qm) rfl py yy (OE OJ hy Qm d) Qw (OB d)
 by_contra! no
 have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy AHd no hh Qm d OJ RA
  rcases hh with h|h|h|h|h<;>lia
 clear * - ha tt mh hn mn hy AHd no Qm d OJ ab RA
 lia
theorem Rsf {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (Qw:Bum a H ρ τ):
 771437*(a%2)<=512620*(8*a+20*ρ-8*τ)+155350*H-256310*a+427183*y-15342*τ+245000*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,AwT,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (OB jl)
 have pl:=f.u jl
 have AHd:-1<=φ:=by clear * - pl;lia
 by_cases zero:τ=0
 . subst τ
   have az:=f.az (OB jl)
   have sz:=f.sz (OB jl)
   have rz:=f.rz (OB jl)
   have L6:=Qw.2
   have Qw:=Qw.1
   unfold EX9 at Qw
   by_cases dd:8*a+20*ρ=0
   .have ItT:a=0:=AwT (by omega) rfl
    subst a
    have LP:ρ=0:=by lia
    subst ρ
    clear * - pl tt mh yl yh sz
    by_cases z:H=0
    .have tq:t=0:=by lia
     subst t;lia
    .lia
   clear * - dd d ha Qw mh OJ AHd yl yh tt L6 az sz rz
   by_cases A4H:8<=8*a+20*ρ
   .clear * - A4H OJ mh AHd yl yh Qw;lia
   have d4:8*a+20*ρ=4:=by clear * - d dd A4H;lia
   rcases OJ with sm|sm
   .have a3:a=3:=by clear * - d4 sm yh ha;lia
    lia
   .have aa:a<=14:=by clear * - L6 d4 sm;lia
    have pick:a=3\/a=8\/a=13:=by clear * - aa d4 ha;lia
    clear * - pick sm d4 AHd tt yl yh mh az sz rz
    rcases pick with rfl|rfl|rfl<;>lia
 have az:=f.az (OB jl)
 have sz:=f.sz (OB jl)
 have rz:=f.rz (OB jl)
 have extra:=s.extra rfl
 have Qm:64<=τ:=by clear * - dv ht zero;lia
 have hy:=yu (OB Qm)
 have ZI:=s.A9G (OB jl) (OB Qm)
 have ht0:0<=t:=by clear * - tt ha mh hy;lia
 have dd:-12<=8*a+20*ρ-8*τ:=by clear * - d;lia
 have py:0<=y:=by clear * - hy;lia
 have yy:y<=1:=by clear * - hy;lia
 have RA:=K8 (OB Qm) ha ht0 py yy dd (ZI.three jl)
 simp only [BbH,AIO] at RA
 have RA: -(a+y+ρ-2*τ)-3*t-4<=4*φ \/t-(a+y+ρ-2*τ)-8<=8*φ:=by
  clear * - RA;lia
 have hh:=CqB s (OB jl) (OC dv Qm) rfl py yy (OE OJ hy Qm d) Qw (OB d)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ=0
 . have hH:=(pos (OB Qm) de).1
   have st:2<=a->3<=t->3*t+(a+y+ρ-2*τ)<=4:=by
    intro aa th
    by_contra! n
    apply ZI.Cym (OB jl) (OE de aa Qm hy) (by clear * - de aa Qm hy hH;omega)
       (OD de aa hy) (OC de hy) _ th (by unfold AIO;clear * - n az sz;omega)
    unfold ufA
    clear * - de aa th Qm hy
    lia
   have par:a%2=0:=by clear * - de az hy dv;lia
   have ab:4*a<=8*a+20*ρ-8*τ+12*y \/2*a<=2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
    clear * - ha tt mh hn mn hy AHd no hh Qm d OJ RA st de
    by_cases aa:2<=a
    . by_cases th:3<=t
      . have hst:=st aa th;rcases hh with h|h|h|h|h<;>lia
      . rcases hh with h|h|h|h|h<;>lia
    . rcases hh with h|h|h|h|h<;>lia
   have K3:3*a<=2*t+2:=by clear * - tt hH de hy ab;lia
   have K7:155350*H-256310*a+427183*y-15342*τ+245000*φ<0:=by
    clear * - no de par
    omega
   have left:320*τ<=1000*a+1460:=by
    rcases RA with h|h<;>linarith only[K7,h,K3,de,tt,hy,Qm,ha]
   have right:51*a<=16*τ+70:=by clear * - st de Qm K3 hy;lia
   have pat:(τ-a-0)%10=0:=by clear * - de az hy dv;lia
   have lim:τ<320:=by
    rcases RA with h|h<;>linarith only[K7,h,K3,de,tt,hy,Qm,ha,AHd]
   have A4W:τ=64\/τ=128\/τ=192\/τ=256:=OD dv Qm lim
   rcases A4W with rfl|rfl|rfl|rfl
   . exact OD left right pat
   . exact OD left right pat
   . exact OD left right pat
   . exact OD left right pat
 have C1I: 4<=8*a+20*ρ-8*τ:=by clear * - d de;lia
 clear * - ha tt mh hn mn hy AHd no hh Qm C1I OJ RA
 rcases hh with h|h|h|h|h<;>lia
theorem Rnh {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 u9R ⟨512620,155350,-256310,427183,-15342,0,245000⟩ EVo h l:=by
 intro k a H ρ τ y t φ i m row dv Qw
 have hi:=row.nn;have hm:=row.mn;have Kw:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 .have c:=Rsb row dw jl Qw;simp [EVo,SK.pen,SK.node,lK.eval];lia
 .have c:=Rsc row dw jl Qw;simp [EVo,SK.pen,SK.node,lK.eval];lia
 .have c:=Rsd row dw jl Qw;simp [EVo,SK.pen,SK.node,lK.eval];lia
 .have c:=Rse row dw jl Qw;simp [EVo,SK.pen,SK.node,lK.eval];lia
 .have c:=Rsf row dw jl Qw;simp [EVo,SK.pen,SK.node,lK.eval];lia
theorem SYt {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),u9R p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 SK.RA EVo 4116302 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (Rnh level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaLocal64u3x64hi
