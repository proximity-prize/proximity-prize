import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 7400000
theorem cmax256_0 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (ds:Deep64 0 a ρ τ y t ψ) (dv:256∣τ) (jl:l=4):
 871237*(a%2)≤500000*(8*a+20*ρ-8*τ)+17950*H-17950*a-714*τ+5460*max 0 (τ-256)+246747*ψ+6907481+146630*i+734600*m:=by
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
 have big:256≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-256)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= -12
 · have hH:=pol
   have lo:-1≤H-a:=by clear * - hH ha mh de;omega
   have top:H-a≤106:=by clear * - de big hy weak hn mn no;omega
   have whi:τ≤511:=by clear * - lo de big hy weak hn mn no;omega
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
   have vals:τ=256:=by clear * - big dv whi;omega
   rcases vals with rfl
   · have hi:H-a≤21:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤24:=by clear * - hi ab hy;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2∨a=12∨a=22:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
 have ge8: -8≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha hn mn mh ge8 big hy pol weak no
 omega
theorem cmax256_1 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (ds:Deep64 1 a ρ τ y t ψ) (dv:256∣τ) (jl:l=4):
 871237*(a%2)≤500000*(8*a+20*ρ-8*τ)+17950*H-17950*a-714*τ+5460*max 0 (τ-256)+246747*ψ+3392191+146630*i+734600*m:=by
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
   clear * - ha tt hn mn mh d pol weak hrz az sz hru ex first0
   omega
 have big:256≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-256)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by omega) (by omega) (by omega)
   have lo:1≤H-a:=by clear * - hH ha mh de;omega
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
   have vals:τ=256∨τ=512:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl
   · have hi:H-a≤106:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤111:=by clear * - hi ab hy;omega
     have res:a%10=5:=by clear * - de az hy;omega
     have span:a=5∨a=15∨a=25∨a=35∨a=45∨a=55∨a=65∨a=75∨a=85∨a=95∨a=105:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
     · have remain:t=10∨t=18∨t=26∨t=34∨t=42∨t=50∨t=58:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=46:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=62:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=78:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=94:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=100:=by clear * - de;omega
         have hh:H=110:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         clear * - no weak hn mn paid
         omega
     · have remain:t=24∨t=32∨t=40∨t=48∨t=56:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl|rfl|rfl|rfl
       · have rr:ρ=96:=by clear * - de;omega
         have hh:H=32:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=96:=by clear * - de;omega
         have hh:H=48:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=96:=by clear * - de;omega
         have hh:H=64:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=96:=by clear * - de;omega
         have hh:H=80:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=96:=by clear * - de;omega
         have hh:H=96:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · have remain:t=38∨t=46∨t=54:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl|rfl
       · have rr:ρ=92:=by clear * - de;omega
         have hh:H=50:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=92:=by clear * - de;omega
         have hh:H=66:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=92:=by clear * - de;omega
         have hh:H=82:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=52:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=88:=by clear * - de;omega
         have hh:H=68:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤38:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤43:=by clear * - hi ab hy;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=1∨a=11∨a=21∨a=31∨a=41:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl|rfl|rfl
     · have remain:t=6∨t=14:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=204:=by clear * - de;omega
         have hh:H=10:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=204:=by clear * - de;omega
         have hh:H=26:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=20∨t=28:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl
       · have rr:ρ=200:=by clear * - de;omega
         have hh:H=28:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=200:=by clear * - de;omega
         have hh:H=44:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · have remain:t=34:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=196:=by clear * - de;omega
         have hh:H=46:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · have remain:t=48:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=192:=by clear * - de;omega
         have hh:H=64:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.one rfl (by decide) (by decide) (by decide)
         clear * - no weak hn mn paid
         omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
 have ge12: -4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha hn mn mh ge12 big hy pol weak no
 omega
theorem cmax256_2 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (ds:Deep64 2 a ρ τ y t ψ) (dv:256∣τ) (jl:l=4):
 871237*(a%2)+(if 1≤a then 120513 else 0)≤500000*(8*a+20*ρ-8*τ)+17950*H-17950*a-714*τ+5460*max 0 (τ-256)+246747*ψ+146630*i+734600*m:=by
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
 have big:256≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-256)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have hard:=s.hard (by omega) (by omega) (by omega)
   have lo:1≤H-a:=by clear * - hH ha mh de;omega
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
   have vals:τ=256∨τ=512:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl
   · have hi:H-a≤79:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤88:=by clear * - hi ab hy;omega
     have res:a%10=1:=by clear * - de az hy;omega
     have span:a=1∨a=11∨a=21∨a=31∨a=41∨a=51∨a=61∨a=71∨a=81:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
     · have remain:t=8∨t=16∨t=24∨t=32∨t=40:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl|rfl|rfl|rfl
       · have rr:ρ=102:=by clear * - de;omega
         have hh:H=14:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=102:=by clear * - de;omega
         have hh:H=30:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=102:=by clear * - de;omega
         have hh:H=46:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=102:=by clear * - de;omega
         have hh:H=62:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=102:=by clear * - de;omega
         have hh:H=78:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         clear * - no weak hn mn paid
         omega
     · have remain:t=14∨t=22∨t=30∨t=38∨t=46:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl|rfl|rfl|rfl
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
       · have rr:ρ=98:=by clear * - de;omega
         have hh:H=48:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=98:=by clear * - de;omega
         have hh:H=64:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=98:=by clear * - de;omega
         have hh:H=80:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=28∨t=36∨t=44∨t=52:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl|rfl|rfl|rfl
       · have rr:ρ=94:=by clear * - de;omega
         have hh:H=34:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=94:=by clear * - de;omega
         have hh:H=50:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
       · have rr:ρ=94:=by clear * - de;omega
         have hh:H=66:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
       · have rr:ρ=94:=by clear * - de;omega
         have hh:H=82:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have paid:=s.two rfl (by decide) (by decide) (by decide)
         obtain ⟨_,st⟩:=ds.tail (by decide)
         clear * - no weak hn mn paid st
         norm_num[LastZero64,LocalFee64,levelBudget64,fee64,credit64,root3,root2,root1] at st <;> omega
     · have remain:t=50:=by clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
       rcases remain with rfl
       · have rr:ρ=90:=by clear * - de;omega
         have hh:H=68:=by clear * - tt hy;omega
         subst ρ;subst H;subst y
         have neg:=hard.more (by omega)
         norm_num[root2,root1] at neg
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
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
 have ge20: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha hn mn mh ge20 big hy pol weak no
 omega
theorem cmax256_3 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (ds:Deep64 3 a ρ τ y t ψ) (dv:256∣τ) (jl:l=4):
 871237*(a%2)≤500000*(8*a+20*ρ-8*τ)+17950*H-17950*a-714*τ+5460*max 0 (τ-256)+246747*ψ-3594175:=by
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
 clear * - dv ha ht tt mh d sim hy weak
 omega
theorem cmax256_4 {l:ℕ} {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (ds:Deep64 4 a ρ τ y t ψ) (dv:256∣τ) (jl:l=4):
 871237*(a%2)≤500000*(8*a+20*ρ-8*τ)+17950*H-17950*a-714*τ+5460*max 0 (τ-256)+246747*ψ:=by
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
 have big:256≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-256)]
 have hy:=yu (by omega)
 have law:=s.law64 (by omega) (by omega)
 by_contra! no
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by omega) de).1
   have lo:0≤H-a:=by clear * - hH ha mh de;omega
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
    by_contra! n
    apply law.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy lo;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root2 root1;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have vals:τ=256∨τ=512:=by clear * - big dv whi;omega
   rcases vals with rfl|rfl
   · have hi:H-a≤72:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤74:=by clear * - hi ab hy;omega
     have res:a%10=6:=by clear * - de az hy;omega
     have span:a=6∨a=16∨a=26∨a=36∨a=46∨a=56∨a=66:=by clear * - am ha res;omega
     rcases span with rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
   · have hi:H-a≤4:=by clear * - ha de hy weak hn mn no;omega
     have am:a≤6:=by clear * - hi ab hy;omega
     have res:a%10=2:=by clear * - de az hy;omega
     have span:a=2:=by clear * - am ha res;omega
     rcases span with rfl
     · clear * - de hy tt hru lo hi no weak mn hn mh hH pol sz ab st;omega
 have ge20: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha hn mn mh ge20 big hy pol weak no
 omega
theorem certmax256 {h:ℤ} {l:ℕ} (level:h=256) (jl:l=4):
 Check64 ⟨500000,17950,-17950,0,-714,5460,246747⟩ eight62 h l:=by
 intro k a H ρ τ y t φ i m ψ row ds dv
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 interval_cases k
 ·have c:=cmax256_0 row ds dw jl;simp [eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax256_1 row ds dw jl;simp [eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax256_2 row ds dw jl;simp [eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax256_3 row ds dw jl;simp [eight62,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cmax256_4 row ds dw jl;simp [eight62,Rate.pen,Rate.node,Mix.eval];omega
def price256_65:Mix:=⟨500000,17950,-17950,0,-714,5460,246747⟩
theorem ext256_65 {a H ρ τ y t φ i m ψ:ℤ}
 (s:Site 4 4 a H ρ τ y t φ i m) (ds:Deep64 4 a ρ τ y t ψ) (dv:256∣τ):
  eight62.den*(a%2)+1250000*y≤
   price256_65.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-256)) ψ:=by
 simp only[eight62,Mix.eval,price256_65]
 by_cases yy:y=0
 ·rw[yy,mul_zero,add_zero]
  have h:=cmax256_4 s ds dv rfl;omega
 have ha:=s.ha
 have mh:=s.mid (by decide)
 have az:=(s.fl (by omega)).az (by omega)
 obtain ⟨⟨yl,yh⟩,yu,d,_,pol,_⟩:=s.out rfl
 have ht:=s.ht
 have yt:τ=0:=by by_contra h;exact yy (yu (by omega))
 have y1:y=1:=by omega
 subst τ y
 have zero:8*a+20*ρ=0→a=0:=by intro he;exact (s.extra rfl).2.2.1 (by omega) rfl
 have deep:=ds.base
 unfold floor64 root4 root3 root2 root1 at deep
 have weak:-1≤ψ:=by clear * - deep;omega
 have high:8≤8*a+20*ρ ∨ (8*a+20*ρ=4∧a%2=0):=by
  clear * - zero d az
  omega
 clear * - ha mh pol weak high
 omega
theorem paymax256 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (extra:8*U+4*256≤S)
 (data:eight62.den*den+eight62.e*E+1250000*1023 ≤
   price256_65.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
   (eight62.z*n0+eight62.o*n1-eight62.v*v)+(eight62.i*i+eight62.m*m)):
 Rate.paid eight62 4007354 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only[Mix.eval,price256_65] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,extra]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
