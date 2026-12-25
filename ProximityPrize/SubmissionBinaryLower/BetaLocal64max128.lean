import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 7400000
theorem cmax128_0 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (ds:Deep64 0 a ρ τ y t ψ) (dv:128∣τ) (jl:l=4):
 818063*(a%2)≤500000*(8*a+20*ρ-8*τ)+151484*H-151484*a+444637*y-31032*τ+38946*max 0 (τ-128)+294438*ψ+7132034+150354*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have deep:=ds.base
 unfold floor64 root4 root3 root2 root1 at deep
 have weak:-1≤ψ:=by clear * - deep;omega
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   by_cases small:8*a+20*ρ= -12
   · have one:a=1:=by clear * - small pol ha;omega
     have rr:ρ= -1:=by clear * - small one;omega
     by_cases low:t=0
     · clear * - one rr low tt deep mn hn
       omega
     have up:8≤t:=by clear * - one rr tt mh hru low;omega
     clear * - small one tt weak up mn hn
     omega
   have large: -8≤8*a+20*ρ:=by clear * - d small;omega
   clear * - ha mh large pol hn mn weak
   omega
 have big:128≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-128)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= -12
 · have hH:=pol
   have lo:-1≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤639:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤ -12+12*y ∨ a≤H-a+ -6+2+7*y:=by
    by_cases cut:4*a≤ -12+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have st:2≤a→3≤t→7*t+(a+y+ρ-2*τ)≤11:=by
    intro aa th
    by_contra! n
    apply law.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy lo;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root2 root1;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have vals:τ=128∨τ=256∨τ=384∨τ=512:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl|rfl
   · have hi:H-a≤23:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤26:=by clear * - hi ab hy;omega
     have res:a%10=4:=by clear * - de az hy;omega
     have span:a=4∨a=14∨a=24:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=6:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=49:=by clear * - de;omega
         have hh:H=7:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=20:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=45:=by clear * - de;omega
         have hh:H=25:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤16:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤19:=by clear * - hi ab hy;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2∨a=12:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=8:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=101:=by clear * - de;omega
         have hh:H=13:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤9:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤12:=by clear * - hi ab hy;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=0∨a=10:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=2:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=153:=by clear * - de;omega
         have hh:H=3:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤3:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤6:=by clear * - hi ab hy;omega
     have res:a%10=8:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge8: -8≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=pol
   have lo:-2≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤383:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤ -8+12*y ∨ a≤H-a+ -4+2+7*y:=by
    by_cases cut:4*a≤ -8+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have st:2≤a→3≤t→7*t+(a+y+ρ-2*τ)≤11:=by
    intro aa th
    by_contra! n
    apply law.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy lo;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root2 root1;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have vals:τ=128∨τ=256:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl
   · have hi:H-a≤9:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤14:=by clear * - hi ab hy;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=7:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤3:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤8:=by clear * - hi ab hy;omega
     have res:a%10=5:=by clear * - de az hy;omega
     have span:a=5:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
 have ge12: -4≤8*a+20*ρ-8*τ:=by clear * - ge8 de;omega
 clear * - ha hn mn mh ge12 big hy pol weak no
 omega
theorem cmax128_1 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (ds:Deep64 1 a ρ τ y t ψ) (dv:128∣τ) (jl:l=4):
 818063*(a%2)≤500000*(8*a+20*ρ-8*τ)+151484*H-151484*a+444637*y-31032*τ+38946*max 0 (τ-128)+294438*ψ+3528588+150354*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have deep:=ds.base
 unfold floor64 root4 root3 root2 root1 at deep
 have weak:-1≤ψ:=by clear * - deep;omega
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ≠ -8:=by intro hh;have:=(pos (by omega)).1;omega
   have first0:8*a+20*ρ= -4→a=7→5≤H:=by intro eq;exact (first (by omega)).1 rfl
   by_cases de:8*a+20*ρ= -4
   · have span:a=2∨a=7:=by clear * - ha de pol;omega
     have bound:=first0 de
     clear * - span bound hn mn de weak mh
     rcases span with rfl|rfl <;> omega
   have large:0≤8*a+20*ρ:=by clear * - d ex de;omega
   clear * - hn mn mh large pol weak
   omega
 have big:128≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-128)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by omega) (by omega) (by omega)
   have lo:1≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤767:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤ -8+12*y ∨ a≤H-a+ -4+2+7*y:=by
    by_cases cut:4*a≤ -8+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have st:2≤a→3≤t→7*t+(a+y+ρ-2*τ)≤11:=by
    intro aa th
    by_contra! n
    apply law.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy lo;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root2 root1;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have vals:τ=128∨τ=256∨τ=384∨τ=512∨τ=640:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl
   · have hi:H-a≤33:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤38:=by clear * - hi ab hy;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=7∨a=17∨a=27∨a=37:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl|rfl
     · have remain:t=16∨t=24:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=48:=by clear * - de;omega
         have hh:H=24:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=48:=by clear * - de;omega
         have hh:H=40:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         clear * - no weak hn mn paid
         omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤27:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤32:=by clear * - hi ab hy;omega
     have res:a%10=5:=by clear * - de az hy;omega
     have span:a=5∨a=15∨a=25:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=10∨t=18:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=14:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=30:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · have remain:t=24:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=96:=by clear * - de;omega
         have hh:H=32:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · have remain:t=38:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=92:=by clear * - de;omega
         have hh:H=50:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
   · have hi:H-a≤20:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤25:=by clear * - hi ab hy;omega
     have res:a%10=3:=by clear * - de az hy;omega
     have span:a=3∨a=13∨a=23:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=4∨t=12:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=152:=by clear * - de;omega
         have hh:H=4:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=152:=by clear * - de;omega
         have hh:H=20:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=18:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=148:=by clear * - de;omega
         have hh:H=22:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         have charge:=hard.tip (by omega) (by decide) (by decide) (by decide)
         norm_num at charge
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid charge st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤13:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤18:=by clear * - hi ab hy;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=1∨a=11:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=6:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=204:=by clear * - de;omega
         have hh:H=10:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤6:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤11:=by clear * - hi ab hy;omega
     have res:a%10=9:=by clear * - de az hy;omega
     have span:a=9:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
 have ge12: -4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have hH:=pol
   have lo:-2≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤639:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤ -4+12*y ∨ a≤H-a+ -2+2+7*y:=by
    by_cases cut:4*a≤ -4+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have vals:τ=128∨τ=256∨τ=384∨τ=512:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl|rfl
   · have hi:H-a≤20:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤27:=by clear * - hi ab hy;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=0∨a=10∨a=20:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=4:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=51:=by clear * - de;omega
         have hh:H=7:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=18:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=47:=by clear * - de;omega
         have hh:H=25:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
   · have hi:H-a≤13:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤20:=by clear * - hi ab hy;omega
     have res:a%10=8:=by clear * - de az hy;omega
     have span:a=8∨a=18:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=12:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=99:=by clear * - de;omega
         have hh:H=15:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
   · have hi:H-a≤7:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤14:=by clear * - hi ab hy;omega
     have res:a%10=6:=by clear * - de az hy;omega
     have span:a=6:=by clear * - am ha res;omega
     rcases span with rfl
     · have remain:t=6:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=151:=by clear * - de;omega
         have hh:H=5:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
   · have hi:H-a≤0:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤7:=by clear * - hi ab hy;omega
     have res:a%10=4:=by clear * - de az hy;omega
     have span:a=4:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
 have ge16: 0≤8*a+20*ρ-8*τ:=by clear * - ge12 de;omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=pol
   have lo:-3≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤383:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤0+12*y ∨ a≤H-a+0+2+7*y:=by
    by_cases cut:4*a≤0+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have vals:τ=128∨τ=256:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl
   · have hi:H-a≤7:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤16:=by clear * - hi ab hy;omega
     have res:a%10=3:=by clear * - de az hy;omega
     have span:a=3∨a=13:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=6:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=50:=by clear * - de;omega
         have hh:H=8:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
   · have hi:H-a≤0:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤9:=by clear * - hi ab hy;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=1:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
 have ge20: 4≤8*a+20*ρ-8*τ:=by clear * - ge16 de;omega
 clear * - ha hn mn mh ge20 big hy pol weak no
 omega
theorem cmax128_2 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (ds:Deep64 2 a ρ τ y t ψ) (dv:128∣τ) (jl:l=4):
 818063*(a%2)+(if 1≤a then 72489 else 0)≤500000*(8*a+20*ρ-8*τ)+151484*H-151484*a+444637*y-31032*τ+38946*max 0 (τ-128)+294438*ψ+150354*i+910372*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have deep:=ds.base
 unfold floor64 root4 root3 root2 root1 at deep
 have weak:-1≤ψ:=by clear * - deep;omega
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ=0→a=0:=by intro e;exact (pos (by omega)).2 rfl
   by_cases small:8*a+20*ρ=0
   · have:=z0 small
     have rr:ρ=0:=by clear * - small this;omega
     by_cases low:t=0
     · clear * - this rr low tt deep mn hn
       omega
     have up:8≤t:=by clear * - this rr tt mh hru low;omega
     clear * - this rr tt up weak mn hn
     omega
   have large:4≤8*a+20*ρ:=by clear * - d small;omega
   clear * - ha tt hn mn mh large pol hrz az sz hru weak
   omega
 have big:128≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-128)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have hard:=s.hard (by omega) (by omega) (by omega)
   have lo:1≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤767:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤0+12*y ∨ a≤H-a+0+2+7*y:=by
    by_cases cut:4*a≤0+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have st:2≤a→3≤t→7*t+(a+y+ρ-2*τ)≤11:=by
    intro aa th
    have e:=hard.higher (by omega) aa th
    unfold root2 root1 at e
    omega
   have vals:τ=128∨τ=256∨τ=384∨τ=512∨τ=640:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl
   · have hi:H-a≤31:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤40:=by clear * - hi ab hy;omega
     have res:a%10=3:=by clear * - de az hy;omega
     have span:a=3∨a=13∨a=23∨a=33:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl|rfl
     · have remain:t=6∨t=14:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=50:=by clear * - de;omega
         have hh:H=8:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=50:=by clear * - de;omega
         have hh:H=24:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · have remain:t=20∨t=28:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=46:=by clear * - de;omega
         have hh:H=26:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=46:=by clear * - de;omega
         have hh:H=42:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤24:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤33:=by clear * - hi ab hy;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=1∨a=11∨a=21∨a=31:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl|rfl
     · have remain:t=8:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=102:=by clear * - de;omega
         have hh:H=14:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=14∨t=22:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=98:=by clear * - de;omega
         have hh:H=16:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         have charge:=hard.tip (by omega) (by decide) (by decide) (by decide)
         norm_num at charge
       · have rr:ρ=98:=by clear * - de;omega
         have hh:H=32:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · have remain:t=28:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=94:=by clear * - de;omega
         have hh:H=34:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤17:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤26:=by clear * - hi ab hy;omega
     have res:a%10=9:=by clear * - de az hy;omega
     have span:a=9∨a=19:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=16:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=150:=by clear * - de;omega
         have hh:H=22:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤11:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤20:=by clear * - hi ab hy;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=7∨a=17:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=10:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=202:=by clear * - de;omega
         have hh:H=12:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤4:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤13:=by clear * - hi ab hy;omega
     have res:a%10=5:=by clear * - de az hy;omega
     have span:a=5:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
 have ge20: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have hH:=pol
   have lo:-4≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤639:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤4+12*y ∨ a≤H-a+2+2+7*y:=by
    by_cases cut:4*a≤4+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have vals:τ=128∨τ=256∨τ=384∨τ=512:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl|rfl
   · have hi:H-a≤17:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤28:=by clear * - hi ab hy;omega
     have res:a%10=6:=by clear * - de az hy;omega
     have span:a=6∨a=16∨a=26:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=8:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=49:=by clear * - de;omega
         have hh:H=9:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=22:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=45:=by clear * - de;omega
         have hh:H=27:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
   · have hi:H-a≤11:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤22:=by clear * - hi ab hy;omega
     have res:a%10=4:=by clear * - de az hy;omega
     have span:a=4∨a=14:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
     · have remain:t=16:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=97:=by clear * - de;omega
         have hh:H=17:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
   · have hi:H-a≤4:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤15:=by clear * - hi ab hy;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2∨a=12:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
   · have hi:H-a≤ -3:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤8:=by clear * - hi ab hy;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=0:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
 have ge24: 8≤8*a+20*ρ-8*τ:=by clear * - ge20 de;omega
 by_cases de:8*a+20*ρ-8*τ= 8
 · have hH:=pol
   have lo:-8≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤383:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤8+12*y ∨ a≤H-a+4+2+7*y:=by
    by_cases cut:4*a≤8+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have vals:τ=128∨τ=256:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl
   · have hi:H-a≤4:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤17:=by clear * - hi ab hy;omega
     have res:a%10=9:=by clear * - de az hy;omega
     have span:a=9:=by clear * - am ha res;omega
     rcases span with rfl
     · have remain:t=10:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
       rcases remain with rfl
       · have rr:ρ=48:=by clear * - de;omega
         have hh:H=10:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
   · have hi:H-a≤ -2:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤11:=by clear * - hi ab hy;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=7:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
 have ge28: 12≤8*a+20*ρ-8*τ:=by clear * - ge24 de;omega
 by_cases de:8*a+20*ρ-8*τ= 12
 · have hH:=pol
   have lo:-12≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤255:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤12+12*y ∨ a≤H-a+6+2+7*y:=by
    by_cases cut:4*a≤12+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have vals:τ=128:=by clear * - big dv whi;omega
   rcases vals with rfl
   · have hi:H-a≤ -9:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤6:=by clear * - hi ab hy;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
 have ge32: 16≤8*a+20*ρ-8*τ:=by clear * - ge28 de;omega
 clear * - ha hn mn mh ge32 big hy pol weak no
 omega
theorem cmax128_3 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (ds:Deep64 3 a ρ τ y t ψ) (dv:128∣τ) (jl:l=4):
 818063*(a%2)≤500000*(8*a+20*ρ-8*τ)+151484*H-151484*a+444637*y-31032*τ+38946*max 0 (τ-128)+294438*ψ-3865898:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have deep:=ds.base
 unfold floor64 root4 root3 root2 root1 at deep
 have weak:-1≤ψ:=by clear * - deep;omega
 by_cases single:τ=128
 · subst τ
   have strong:24≤8*a+20*ρ-8*128:=by clear * - sim d;omega
   clear * - mh strong sim hy weak
   omega
 have cases:τ=0∨256≤τ:=by clear * - single dv ht;omega
 clear * - cases mh d sim hy weak
 rcases cases with rfl|high <;> omega
theorem cmax128_4 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (ds:Deep64 4 a ρ τ y t ψ) (dv:128∣τ) (jl:l=4):
 818063*(a%2)≤500000*(8*a+20*ρ-8*τ)+151484*H-151484*a+444637*y-31032*τ+38946*max 0 (τ-128)+294438*ψ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have deep:=ds.base
 unfold floor64 root4 root3 root2 root1 at deep
 have weak:-1≤ψ:=by clear * - deep;omega
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ=0→a=0:=by intro e;exact ext0 (by omega) rfl
   by_cases small:8*a+20*ρ=0
   · have:=z0 small
     have rr:ρ=0:=by clear * - small this;omega
     have yy:y=0:=by clear * - this rr yl yh az;omega
     subst y
     by_cases low:t=0
     · clear * - this rr low tt deep mn hn
       omega
     have up:8≤t:=by clear * - this rr tt mh hru low;omega
     clear * - this rr tt up weak mn hn
     omega
   have large:4≤8*a+20*ρ:=by clear * - d small;omega
   clear * - ha tt mh yl yh large pol weak do0 az sz hrz
   omega
 have big:128≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-128)]
 have hy:=yu (by omega)
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by omega) de).1
   have lo:0≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤895:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤0+12*y ∨ a≤H-a+0+2+7*y:=by
    by_cases cut:4*a≤0+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have st:2≤a→3≤t→7*t+(a+y+ρ-2*τ)≤11:=by
    intro aa th
    by_contra! n
    apply law.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy lo;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root2 root1;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have vals:τ=128∨τ=256∨τ=384∨τ=512∨τ=640∨τ=768:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl
   · have hi:H-a≤33:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤35:=by clear * - hi ab hy;omega
     have res:a%10=8:=by clear * - de az hy;omega
     have span:a=8∨a=18∨a=28:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=16:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=48:=by clear * - de;omega
         have hh:H=24:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤26:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤28:=by clear * - hi ab hy;omega
     have res:a%10=6:=by clear * - de az hy;omega
     have span:a=6∨a=16∨a=26:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=10:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=14:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=24:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=96:=by clear * - de;omega
         have hh:H=32:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤20:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤22:=by clear * - hi ab hy;omega
     have res:a%10=4:=by clear * - de az hy;omega
     have span:a=4∨a=14:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤13:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤15:=by clear * - hi ab hy;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2∨a=12:=by clear * - am ha res;omega
     rcases span with rfl|rfl
     · have remain:t=6:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=204:=by clear * - de;omega
         have hh:H=10:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤6:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤8:=by clear * - hi ab hy;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=0:=by clear * - am ha res;omega
     rcases span with rfl
     · have remain:t=0:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=256:=by clear * - de;omega
         have hh:H=0:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
   · have hi:H-a≤0:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤2:=by clear * - hi ab hy;omega
     have res:a%10=8:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge20: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have hH:=pol
   have lo:-4≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤639:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤4+12*y ∨ a≤H-a+2+2+7*y:=by
    by_cases cut:4*a≤4+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have st:2≤a→3≤t→7*t+(a+y+ρ-2*τ)≤11:=by
    intro aa th
    by_contra! n
    apply law.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy lo;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root2 root1;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have vals:τ=128∨τ=256∨τ=384∨τ=512:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl|rfl
   · have hi:H-a≤20:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤24:=by clear * - hi ab hy;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=1∨a=11∨a=21:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · have remain:t=4:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=51:=by clear * - de;omega
         have hh:H=7:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=18:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=47:=by clear * - de;omega
         have hh:H=25:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have fail:=(ds.tail (by decide)).parity
         norm_num[root3,root2,root1] at fail
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤13:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤17:=by clear * - hi ab hy;omega
     have res:a%10=9:=by clear * - de az hy;omega
     have span:a=9:=by clear * - am ha res;omega
     rcases span with rfl
     · have remain:t=12:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=99:=by clear * - de;omega
         have hh:H=15:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
   · have hi:H-a≤6:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤10:=by clear * - hi ab hy;omega
     have res:a%10=7:=by clear * - de az hy;omega
     have span:a=7:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤0:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤4:=by clear * - hi ab hy;omega
     have res:a%10=5:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge24: 8≤8*a+20*ρ-8*τ:=by clear * - ge20 de;omega
 by_cases de:8*a+20*ρ-8*τ= 8
 · have hH:=pol
   have lo:-8≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤511:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤8+12*y ∨ a≤H-a+4+2+7*y:=by
    by_cases cut:4*a≤8+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have vals:τ=128∨τ=256∨τ=384:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl|rfl
   · have hi:H-a≤7:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤13:=by clear * - hi ab hy;omega
     have res:a%10=4:=by clear * - de az hy;omega
     have span:a=4:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
   · have hi:H-a≤0:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤6:=by clear * - hi ab hy;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
   · have hi:H-a≤ -7:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤2:=by clear * - hi ab hy;omega
     have res:a%10=0:=by clear * - de az hy;omega
     have span:a=0:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab;omega
 have ge28: 12≤8*a+20*ρ-8*τ:=by clear * - ge24 de;omega
 by_cases de:8*a+20*ρ-8*τ= 12
 · have hH:=pol
   have lo:-12≤H-a:=by clear * - hH ha mh de hy;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤255:=by clear * - lo de big hy weak hn mn no;omega
   have ab:4*a≤12+12*y ∨ a≤H-a+6+2+7*y:=by
    by_cases cut:4*a≤12+12*y
    · exact Or.inl cut
    right
    have cap:=law.cap (by omega) (by clear * - de ha hy big;omega)
       (by clear * - de ha hy big lo;omega) (by clear * - de cut;omega)
    unfold levelBudget64 at cap
    clear * - tt cap de top big hy ha
    omega
   have vals:τ=128:=by clear * - big dv whi;omega
   rcases vals with rfl
   · have hi:H-a≤ -7:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤3:=by clear * - hi ab hy;omega
     have res:a%10=7:=by clear * - de az hy;omega
     clear * - ha am res;omega
 have ge32: 16≤8*a+20*ρ-8*τ:=by clear * - ge28 de;omega
 clear * - ha hn mn mh ge32 big hy pol weak no
 omega
theorem certmax128 {h:ℤ} {l:ℕ} (level:h=128) (jl:l=4):
 Check64 ⟨500000,151484,-151484,444637,-31032,38946,294438⟩ tall h l:=by
 intro k a H ρ τ y t φ i m ψ row ds dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=cmax128_0 row ds dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax128_1 row ds dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax128_2 row ds dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax128_3 row ds dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax128_4 row ds dw jl;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem paymax128 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B) (extra:8*U+4*h≤S)
 (invoice:∀ (p:Mix) (r:Rate),Check64 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=128) (jl:l=4):
 Rate.paid tall 4028856 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmax128 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,extra,level]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
