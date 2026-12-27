import ProximityPrize.SubmissionBinaryLower.BetaUniformCore69
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
import ProximityPrize.SubmissionBinaryLower.BetaUniformFirst69
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeFirst70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.BetaTapeLater70
import ProximityPrize.SubmissionBinaryLower.Beta9bTwo69
import ProximityPrize.SubmissionBinaryLower.BetaMarkedPayer70
import ProximityPrize.SubmissionBinaryLower.BetaTall52
import ProximityPrize.SubmissionBinaryLower.BetaSteep69
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u3x64hi
import ProximityPrize.SubmissionBinaryLower.BetaLocal10bStep63
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem chigh32L4_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤504958*(8*a+20*ρ-8*τ)+115783*H-155447*a-26466*τ+56000*max 0 (τ-32)+7150963+148118*i+912788*m:=by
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
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear * - ha tt hn mn mh d pol hrz az sz hru
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= -12
 · have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha pol mh big de hy tt stopB;omega
   have pattern64:(τ-a-4)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol dv pattern64 no compact64 pattern64;omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   rcases branches with rfl|rfl
   · have pick64:a=8:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=0∨a=10:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega

 have ge8:-8≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 clear * - ha hn mn mh ge8 big hy pol cc68
 omega
theorem chigh32L4_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤504958*(8*a+20*ρ-8*τ)+115783*H-155447*a-26466*τ+56000*max 0 (τ-32)+3537954+148118*i+912788*m:=by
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
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru ex first0
   by_cases neg:8*a+20*ρ= -4
   ·have aa:a=7:=by clear * - ha neg az pol;omega
    subst a
    omega
   ·have ge0:0≤8*a+20*ρ:=by clear * - d ex neg;omega
    clear * - ha hn mn mh ge0 pol
    omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2≤a→1≤ i:=fun aa=>s.one rfl aa (by omega) (by omega)
   have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have cp:2≤a→4*(levelBudget64 a ρ τ y t-1-t)≤4:=by
    intro aa
    have b:=steps.cap (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega) (by clear * - de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear * - b;omega
   have tip:2≤a→3*a≤2*t+4:=by
    intro aa
    have b:=cp aa
    unfold levelBudget64 at b
    have st:=stop aa (by clear * - aa hH tt hy;omega)
    clear * - de aa b big hy st tt hH
    omega
   have hard:=s.hard (by omega) (by omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by omega)
   simp only [root1] at odd
   have more:=hard.more (by omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;omega
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru stopB tip more pay compact64 pattern64
   by_contra! no
   have top:τ≤191:=by clear * - ha hn mn mh de big hy hH no compact64 pattern64;omega
   have branches:τ=32∨τ=64∨τ=96∨τ=128∨τ=160:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl|rfl
   · have pick64:a=1:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=3∨a=13:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=5∨a=15∨a=25:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl <;> omega
   · have pick64:a=7∨a=17∨a=27:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl <;> omega
   · have pick64:a=9∨a=19∨a=29∨a=39:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl|rfl <;> omega

 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= -4
 · have bad:=s.fresh1 rfl
   clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru bad cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;>omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   have even68:a%2=0:=by clear * - az de hy;omega
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases cc68 with c|c|c|c|c <;> omega
 have ge16:0≤8*a+20*ρ-8*τ:=by clear * - de ge12;omega
 clear * - ha hn mn mh ge16 big hy pol cc68
 omega
theorem chigh32L4_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)+(if 1≤a then 72680 else 0)≤504958*(8*a+20*ρ-8*τ)+115783*H-155447*a-26466*τ+56000*max 0 (τ-32)+148118*i+912788*m:=by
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
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 rw[ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by omega) (by omega)
   have hard:=s.hard (by omega) (by omega) (Or.inr ⟨rfl,de⟩)
   have plus:=hard.plus (by omega)
   have invalid:5≤a→3*a≥2*t+3→a+y+ρ-2*τ≤ -5→False:=by
    intro aa double neg
    have impossible:=hard.tip (by omega) aa double neg
    omega
   have odd:=hard.odd (by omega)
   simp only [root1] at plus odd
   have more:=hard.more (by omega)
   have higher:=hard.higher (by omega)
   simp only [root2,root1] at more higher
   have small:2*a≤τ:=by clear * - de ha hH big tt hy plus;omega
   have residue:(τ-a-5)%10=0:=by clear * - de az hy dv;omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt higher;omega
   have pattern64:(τ-a-5)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru more higher pay invalid compact64 pattern64
   by_contra! no
   have top:τ≤159:=by clear * - ha hn mn mh de big hy hH no compact64 pattern64 pay;omega
   have branches:τ=32∨τ=64∨τ=96∨τ=128:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl
   · have pick64:a=7:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=9:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=1∨a=11∨a=21:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl
     · omega
     · have fix:t=14:=by clear * - hn mn hH pay no hru de tt hy;omega
       exact invalid (by decide) (by omega) (by clear * - de hy;omega)
     · omega
   · have pick64:a=3∨a=13∨a=23∨a=33:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl|rfl <;> omega

 have ge20:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · clear * - ha hn mn tt mh de hrz az sz dv big hy pol hru cc68
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no cc68;rcases cc68 with c|c|c|c|c <;>omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   have even68:a%2=0:=by clear * - az de hy;omega
   clear * - branches even68 hn mn mh de hy pol tt no cc68 ha
   rcases cc68 with c|c|c|c|c <;> omega
 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;omega
 clear * - ha hn mn mh ge24 big hy pol cc68
 omega
theorem chigh32L4_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤504958*(8*a+20*ρ-8*τ)+115783*H-155447*a-26466*τ+56000*max 0 (τ-32)-3881740:=by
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
 clear * - ha ht tt mh d sim hy
 omega
theorem chigh32L4_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 820235*(a%2)≤504958*(8*a+20*ρ-8*τ)+115783*H-155447*a-26466*τ+56000*max 0 (τ-32):=by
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
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>ext0 e rfl
   have pole:=pole.1
   unfold Pole65 at pole
   clear * - pole ha tt mh yl yh d pol z0 do0 az sz hrz
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 have hy:=yu (by omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 by_cases de:8*a+20*ρ-8*τ= 0
 · obtain ⟨hH,ho⟩:=pos (by omega) de
   have ex:3≤a→a≠H:=fun aa eq=>ext1 de eq (by omega) (by omega) (by omega) aa
   have ex2:τ=32→a=2→a≠H:=fun et aa eq=>ext2 de eq (by omega) (by omega) et aa
   have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-0)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru stopB ex ex2 compact64 pattern64
   by_contra! no
   have top:τ≤159:=by clear * - ha hn mn mh de big hy hH dv pattern64 no compact64 pattern64;omega
   have branches:τ=32∨τ=64∨τ=96∨τ=128:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl
   · have pick64:a=2:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=4∨a=14:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=6∨a=16:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=8∨a=18∨a=28:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl <;> omega

 have ge20:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 by_cases de:8*a+20*ρ-8*τ= 4
 · have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have compact64:4*a≤τ+4:=by clear * - ha pol mh big de hy tt stopB;omega
   have pattern64:(τ-a-7)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy pol hru stopB compact64 pattern64
   by_contra! no
   have top:τ≤95:=by clear * - ha hn mn mh de big hy pol no compact64 pattern64;omega
   have branches:τ=32∨τ=64:=by clear * - big dv top;omega
   rcases branches with rfl|rfl
   · have pick64:a=5:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl;omega
   · have pick64:a=7∨a=17:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega

 have ge24:8≤8*a+20*ρ-8*τ:=by clear * - de ge20;omega
 clear * - ha hn mn mh ge24 big hy pol cc68
 omega
theorem certhigh32L4 {h:ℤ} {l:ℕ} (level:h=32) (jl:l=4):
 CheckCut72 ⟨504958,115783,-155447,0,-26466,56000,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 subst h;have dw:=dv
 have bonus68:max 0 (τ-32)≤excess65 32 τ:=by unfold excess65;split_ifs <;>omega
 interval_cases k
 ·have c:=chigh32L4_0 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_1 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_2 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_3 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=chigh32L4_4 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payhigh32L4 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckCut72 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=4):
 Rate.paid tall 4066110 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certhigh32L4 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 4300000
theorem cb12_32_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤505337*(8*a+20*ρ-8*τ)+208093*H-250789*a-48832*τ+73813*max 0 (τ-32)+59695*φ+7322287+155528*i+942184*m+1237542*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by omega)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol
   subst y
   by_cases low:8*a+20*ρ= -12
   ·have aa:a=1:=by clear * - low pol ha;omega
    have rr:ρ= -1:=by clear * - low aa;omega
    subst a;subst ρ
    clear * - tt pl mh hn mn
    by_cases hm:H= -1
    ·have et:t=0:=by omega
     subst t;omega
    ·omega
   clear * - d ha low pol mh weak hn mn
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 rw [max_eq_right (by omega:0≤τ-32)]
 by_cases lo:8*a+20*ρ-8*τ= -12
 · have par:a%2=0:=by clear * - az hy dv lo;omega
   clear * - par lo mh pol hy big weak hn mn cc68
   omega
 have more:-8≤8*a+20*ρ-8*τ:=by clear * - d lo;omega
 clear * - more mh pol hy big weak hn mn cc68
 omega
theorem cb12_32_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤505337*(8*a+20*ρ-8*τ)+208093*H-250789*a-48832*τ+73813*max 0 (τ-32)+59695*φ+3640205+155528*i+942184*m+1237542*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=2500)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 by_cases low:8*a+20*ρ-8*τ= -8
 · have hard:=s.hard (by omega) big (by omega)
   have hh:=(pos low).2
   have up:32≤τ:=by clear * - big dv;omega
   have az:=f.az (by omega)
   have rz:=f.rz (by omega)
   have sz:=f.sz (by omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (by omega:0≤τ-32)]
   by_contra! no
   have hi:H-a≤11:=by
    have pattern70:64≤τ ∨ a≤11 ∨ 21≤a:=by
     have phase:τ=32∨64≤τ:=by clear * - dv up;omega
     rcases phase with rfl|h
     ·clear * - az hy low;omega
     ·exact Or.inl h
    have parity70:H-a≤11∨13≤H-a:=by clear * - tt hy;omega
    clear * - no low weak hy hn mn up cc68 pattern70 parity70
    rcases cc68 with c|c|c|c|c <;> omega
   have ab:a≤H-a+5:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> omega
   have ts:τ=32∨τ=64∨τ=96:=by clear * - no low weak hy hn mn hh up dv ab;omega
   have odd:=hard.odd (by omega)
   unfold root1 at odd
   rcases ts with rfl|rfl|rfl
   · have span:a=1∨a=11:=by clear * - az hy low ha ab hi;omega
     clear * - span odd third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> omega
   · have span:a=3:=by clear * - az hy low ha ab no hn mn weak;omega
     clear * - span third low tt hy no hn mn weak hh hrz pay
     omega
   · have span:a=5:=by clear * - az hy low ha ab no hn mn weak;omega
     have charge:=hard.tip (by omega) (by omega)
       (by clear * - span tt hy low no hn mn weak;omega) (by clear * - span hy low;omega)
     clear * - span charge low hy no mn hn weak hh
     omega
 have up:32≤τ:=by clear * - big dv;omega
 have more: -4≤8*a+20*ρ-8*τ:=by clear * - d low;omega
 have tied72:8*a+20*ρ-8*τ= -4→a≤H+1:=by clear * - tt hy pol up ha;omega
 clear * - up more ha mh pol weak hn mn hy cc68 tied72
 by_cases near72:8*a+20*ρ-8*τ= -4
 · have h72:=tied72 near72
   have cut:a≤5∨6≤a:=by omega
   clear * - cut h72 near72 up weak hn mn hy cc68
   rcases cut with h|h <;> rcases cc68 with c|c|c|c|c <;> omega
 have ge72:0≤8*a+20*ρ-8*τ:=by omega
 clear * - up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem cb12_32_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39380 else 0)≤505337*(8*a+20*ρ-8*τ)+208093*H-250789*a-48832*τ+73813*max 0 (τ-32)+59695*φ+155528*i+942184*m+1237542*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=2500)
 have big:8≤τ:=by clear * - dv ht zero;omega
 rw [ite_eq_left (by omega:0<τ)] at hy
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 by_cases low:8*a+20*ρ-8*τ= 0
 · have hard:=s.hard (by omega) big (by omega)
   have hh:=(pos low).1 (by omega)
   have up:32≤τ:=by clear * - big dv;omega
   have az:=f.az (by omega)
   have rz:=f.rz (by omega)
   have sz:=f.sz (by omega)
   have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
   have third:=hard.third jl
   unfold root2 root1 at third
   rw[max_eq_right (by omega:0≤τ-32)]
   by_contra! no
   have hi:H-a≤9:=by
    clear * - no low weak hy hn mn up cc68 tt
    rcases cc68 with c|c|c|c|c <;> omega
   have ab:a≤H-a+9:=by
    clear * - low hh hi ha hy up cc68
    rcases cc68 with c|c|c|c|c <;> omega
   have ts:τ=32∨τ=64:=by clear * - no low weak hy hn mn hh up dv ab;omega
   rcases ts with rfl|rfl
   · have span:a=7∨a=17:=by clear * - az hy low ha ab hi;omega
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     rcases span with rfl|rfl <;> omega
   · have span:a=9:=by clear * - az hy low ha ab no hn mn weak;omega
     clear * - span third low tt hy no hn mn weak ab hh hrz pay
     omega
 have up:32≤τ:=by clear * - big dv;omega
 have more: 4≤8*a+20*ρ-8*τ:=by clear * - d low;omega
 clear * - up more ha mh pol weak hn mn hy cc68
 by_cases near72:8*a+20*ρ-8*τ=4
 · have cut:a≤3 ∨ a=4 ∨ 5≤a:=by omega
   rcases cut with h|h|h <;> rcases cc68 with c|c|c|c|c <;> omega
 have ge72:8≤8*a+20*ρ-8*τ:=by omega
 clear * - up ge72 ha mh pol weak hn mn hy cc68
 rcases cc68 with c|c|c|c|c <;> omega
theorem cb12_32_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤505337*(8*a+20*ρ-8*τ)+208093*H-250789*a-48832*τ+73813*max 0 (τ-32)+59695*φ-3965149+1237542*y:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 grind -ring (liaSteps:=2500)
theorem cb12_32_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤505337*(8*a+20*ρ-8*τ)+208093*H-250789*a-48832*τ+73813*max 0 (τ-32)+59695*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 by_cases zero:τ=0
 · subst τ
   have pole:=pole.1
   unfold Pole65 at pole
   by_cases dd:8*a+20*ρ=0
   ·have azero:a=0:=ext0 (by omega) rfl
    subst a
    have rz0:ρ=0:=by omega
    subst ρ
    clear * - pl tt mh yl yh
    by_cases z:H=0
    ·have tq:t=0:=by omega
     subst t;omega
    ·omega
   clear * - dd d ha pole mh pol weak yl yh
   by_cases enough:8≤8*a+20*ρ
   ·omega
   have d4:8*a+20*ρ=4:=by clear * - d dd enough;omega
   rcases pol with sm|sm
   ·have a3:a=3:=by clear * - d4 sm yh ha;omega
    omega
   ·omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 have sy:=yu (by omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol sy big;omega
 have cc68:=clip72 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole (by omega)
 have law:=s.law64 (by omega) (by omega)
 rw[max_eq_right (by omega:0≤τ-32)]
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_contra! no
 have dd:8*a+20*ρ-8*τ=0∨8*a+20*ρ-8*τ=4:=by
  have even72:a%2=1→1≤H:=by clear * - tt sy mh;omega
  clear * - no d weak big pol sy mh cc68 even72
  by_cases e:8*a+20*ρ-8*τ=8
  · have cut:a≤7 ∨ a=8 ∨ 9≤a:=by omega
    rcases cut with h|h|h <;> rcases cc68 with c|c|c|c|c <;> omega
  rcases cc68 with c|c|c|c|c <;> omega
 have hi:H-a≤19:=by
  have phase70:8*a+20*ρ-8*τ=0→a%2=0:=by
   intro de
   clear * - az sy de dv;omega
  clear * - dd big no weak cc68 sy phase70 ha
  rcases cc68 with c|c|c|c|c <;> omega
 have lo: -4≤H-a:=by clear * - dd pol sy mh;omega
 have ab:4*a≤8*a+20*ρ-8*τ ∨ 2*a≤2*(H-a)+(8*a+20*ρ-8*τ)+4:=by
  by_cases cut:4*a≤8*a+20*ρ-8*τ
  · exact Or.inl cut
  right
  have q:=law.cap (by omega) (by clear * - dd ha sy big;omega)
    (by clear * - dd ha sy big lo;omega) (by clear * - cut sy;omega)
  unfold levelBudget64 at q
  clear * - dd tt ha big hi sy q
  omega
 rcases dd with de|de
 · have hH:=(pos (by omega) de).1
   have pat:(τ-a)%10=0:=by clear * - az sy de dv;omega
   have low:τ≤96:=by clear * - dv big pat no weak de hH ab;omega
   have ts:τ=32∨τ=64∨τ=96:=by clear * - low dv big;omega
   rcases ts with rfl|rfl|rfl
   · have rest:a=2∧ρ=12∧(t=2∨t=6):=by
      have small:a≤12:=by clear * - pat ha no weak de ab;omega
      have vals:a=2∨a=12:=by clear * - pat ha small;omega
      clear * - vals hH no weak de ab sy hrz tt sz
      rcases vals with rfl|rfl <;>omega
     obtain ⟨rfl,rfl,small|large⟩:=rest
     · exact ext2 de (by omega) (by omega) (by omega) rfl rfl
     · subst t;subst y
       have paid:=law.three jl
       norm_num[fee64,levelBudget64,root2,root1] at paid
       clear * - paid no tt
       omega
   · have sm:a=4:=by clear * - ha pat no weak de ab;omega
     clear * - hH no weak de ab hrz sy tt sz sm
     subst a
     omega
   · clear * - ha hH pat no weak de ab hrz sy tt sz
     omega
 · have pat:(τ-a-7)%10=0:=by clear * - az sy de dv;omega
   have ts:τ=32∨τ=64:=by clear * - de big dv lo no weak ab pol sy mh;omega
   clear * - de ts pat ha tt sy pol hrz no weak ab
   rcases ts with rfl|rfl <;> omega
def mix15:Mix:=⟨505337,208093,-250789,0,-48832,73813,59695⟩
theorem node15 {k l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (row:Site k l a H ρ τ y t φ i m) (cap:k≤3) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 steep69.den*(a%2)+steep69.pen k a ≤
 mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ+steep69.node k+(steep69.i*i+steep69.m*m)+1237542*y:=by
 subst h
 interval_cases k
 ·have c:=cb12_32_0 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_1 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cb12_32_2 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega
 ·have hi:=row.nn;have hm:=row.mn;have c:=cb12_32_3 row dv jl pole;simp[steep69,mix15,Rate.pen,Rate.node,Mix.eval];omega

theorem outside15 {l:ℕ} {a H ρ τ y t φ i m h:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (level:h=32) (dv:h∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 steep69.den*(a%2) ≤ mix15.eval (8*a+20*ρ-8*τ) H a y τ (max 0 (τ-h)) φ:=by
 subst h
 have c:=cb12_32_4 s dv jl pole
 simp only[steep69,mix15,Mix.eval]
 omega
theorem cost15 {W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (narrow:3*Yn≤S+4550)
 (data:steep69.den*den+steep69.e*E ≤
 mix15.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (steep69.z*n0+steep69.o*n1-steep69.v*v)+(steep69.i*i+steep69.m*m)+1237542*Yn):
 Rate.paid steep69 4084340 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 simp only [mix15,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end

section
set_option linter.all false

section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c9a_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*max 0 (τ-4)+408*φ+9056:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9a_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ+4527+116*i:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases local70:8*a+20*ρ-8*τ= -8 ∧ τ=4
 · obtain ⟨de1,rfl⟩:=local70
   have hh:=(pos de1).2
   have hp:=pay
   rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
   subst a;clear * - hn hp ha tt hh pl par hy;omega
 suffices aux:445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ+4527 by omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   ·exact (local70 ⟨de1,small⟩).elim
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
   · by_cases htz:1≤τ-5*z-1 ∨ t+(τ-5*z-1+1+2*z-2*τ)<0
     · have bA':=bA hneg htz
       clear * - ha hi tt hh dv fa bA';omega
     · clear * - ha hi tt hh dv fa hneg htz;omega
   clear * - ha hi tt hh dv fa hneg
   by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.a j
   clear * - ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null70:τ=0
   ·subst τ;grind -ring
   have hi70:12≤τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   clear * - hi70 ha tt mh dv pl hy pol az par
   by_cases far70:36≤τ
   ·omega
   rcases (show τ=12∨τ=16∨τ=20∨τ=24∨τ=28∨τ=32 by clear * - hi70 far70 dv;omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   clear * - ha ht tt mh hy pol fa dv pl par
   by_cases zero70:τ=0
   ·subst τ;grind -ring
   by_cases few70:τ=4
   ·subst τ;grind -ring
   by_cases eq70:τ=8
   ·subst τ;grind -ring
   have lo70:12≤τ:=by omega
   rw[if_neg eq70,max_eq_right (by omega)]
   by_cases far70:16≤τ
   ·omega
   have u70:τ=12:=by clear * - lo70 far70 dv;omega
   subst τ;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 by_cases eq:8*a+20*ρ-8*τ=4
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - eq;omega
   subst a;grind -ring
 by_cases eq2:8*a+20*ρ-8*τ=8
 · rw[eq2];clear * - eq2 ha ht tt mh hy pol fa dv pl;by_cases hot70:τ=0 <;> omega
 have h12:12≤8*a+20*ρ-8*τ:=by clear * - eq eq2 big;omega
 clear * - h12 ha ht mh hy pol pl;omega
theorem c9a_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   clear * - ha hi tt hpos dv fa bA;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - small ha ht mh dv hτ0 tt hy;omega
   have az:=f.a j
   clear * - bound ht ha dv hτ0 hy pl az par tt
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 have sharp:=s.double63
 clear * - big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c9a_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*max 0 (τ-4)+408*φ-4506:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 grind -ring
theorem c9a_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+797*H-293*a+228*y-807*τ+876*(if τ=8 then τ else max 0 (τ-4))+408*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have noFour:=s.exteriorFour66
 have law (hτ:8≤τ) : min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)≤φ:=
  (s.law64 (by omega) hτ).zero j
 have four:=s.outsideFour64 rfl j
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases hτ:8≤τ
 · have v:=law hτ
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   have lo:a≤8*a+20*ρ-8*τ+H:=by clear * - d pol mh;omega
   have easy (neg:a+0+ρ-2*τ≤0) : -(a+0+ρ-2*τ)-2 ≤ 2*φ:=by
    clear * - v neg ha d tt mh hτ
    omega
   clear * - d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · omega
   have next:12≤τ:=by omega
   by_cases neg:a+0+ρ-2*τ≤0
   · have:=easy neg
     by_cases z:H=0 <;> omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 by_cases eq:8*a+20*ρ-8*τ=16
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear * - eq;omega
   subst ρ;have ea:a=τ-5*z+2:=by clear * - eq;omega
   subst a;grind -ring
 have h20:20≤8*a+20*ρ-8*τ:=by clear * - big eq;omega
 clear * - h20 ha ht mh yl yh yu pol pl exterior dv;omega
theorem cert9a {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 Check65 ⟨437000,797000,-293000,228000,-807000,876000,408000⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c9a_0 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_1 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay9a {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:A+4*R≤W-4):
 Rate.paid marked70 4293300 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9a level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaLocal9aStep63
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c10_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*max 0 (τ-4)+417*φ+9056:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c10_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ+4527+116*i:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases local70:8*a+20*ρ-8*τ= -8 ∧ τ=4
 · obtain ⟨de1,rfl⟩:=local70
   have hh:=(pos de1).2
   have hp:=pay
   rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
   subst a;clear * - hn hp ha tt hh pl par hy;omega
 suffices aux:445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ+4527 by omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   ·exact (local70 ⟨de1,small⟩).elim
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
   · by_cases htz:1≤τ-5*z-1 ∨ t+(τ-5*z-1+1+2*z-2*τ)<0
     · have bA':=bA hneg htz
       clear * - ha hi tt hh dv fa bA';omega
     · clear * - ha hi tt hh dv fa hneg htz;omega
   clear * - ha hi tt hh dv fa hneg
   by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.a j
   clear * - ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null70:τ=0
   ·subst τ;grind -ring
   have hi70:12≤τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   clear * - hi70 ha tt mh dv pl hy pol az par
   by_cases far70:36≤τ
   ·omega
   rcases (show τ=12∨τ=16∨τ=20∨τ=24∨τ=28∨τ=32 by clear * - hi70 far70 dv;omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   clear * - ha ht tt mh hy pol fa dv pl par
   by_cases zero70:τ=0
   ·subst τ;grind -ring
   by_cases few70:τ=4
   ·subst τ;grind -ring
   by_cases eq70:τ=8
   ·subst τ;grind -ring
   have lo70:12≤τ:=by omega
   rw[if_neg eq70,max_eq_right (by omega)]
   by_cases far70:16≤τ
   ·omega
   have u70:τ=12:=by clear * - lo70 far70 dv;omega
   subst τ;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 by_cases eq:8*a+20*ρ-8*τ=4
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - eq;omega
   subst a;grind -ring
 by_cases eq2:8*a+20*ρ-8*τ=8
 · rw[eq2];clear * - eq2 ha ht tt mh hy pol fa dv pl;by_cases hot70:τ=0 <;> omega
 have h12:12≤8*a+20*ρ-8*τ:=by clear * - eq eq2 big;omega
 clear * - h12 ha ht mh hy pol pl;omega
theorem c10_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   clear * - ha hi tt hpos dv fa bA;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - small ha ht mh dv hτ0 tt hy;omega
   have az:=f.a j
   clear * - bound ht ha dv hτ0 hy pl az par tt
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 have sharp:=s.double63
 clear * - big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c10_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*max 0 (τ-4)+417*φ-4506:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 grind -ring
theorem c10_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 445*(a%2)≤432*(8*a+20*ρ-8*τ)+749*H-205*a+303*y-852*τ+934*(if τ=8 then τ else max 0 (τ-4))+417*φ:=by
 have j:=jl;have jl:l≤2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have noFour:=s.exteriorFour66
 have law (hτ:8≤τ) : min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)≤φ:=
  (s.law64 (by omega) hτ).zero j
 have four:=s.outsideFour64 rfl j
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases hτ:8≤τ
 · have v:=law hτ
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   have lo:a≤8*a+20*ρ-8*τ+H:=by clear * - d pol mh;omega
   have easy (neg:a+0+ρ-2*τ≤0) : -(a+0+ρ-2*τ)-2 ≤ 2*φ:=by
    clear * - v neg ha d tt mh hτ
    omega
   clear * - d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · omega
   have next:12≤τ:=by omega
   by_cases neg:a+0+ρ-2*τ≤0
   · have:=easy neg
     by_cases z:H=0 <;> omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 by_cases eq:8*a+20*ρ-8*τ=16
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear * - eq;omega
   subst ρ;have ea:a=τ-5*z+2:=by clear * - eq;omega
   subst a;grind -ring
 have h20:20≤8*a+20*ρ-8*τ:=by clear * - big eq;omega
 clear * - h20 ha ht mh yl yh yu pol pl exterior dv;omega
theorem cert10 {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 Check65 ⟨432000,749000,-205000,303000,-852000,934000,417000⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c10_0 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_1 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c10_4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid marked70 4293300 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert10 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end

section
set_option linter.all false
set_option Elab.async false

section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

theorem uniform65_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+3000*τ-3965149:=by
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
 clear * - ha ht tt mh d sim hy
 omega
theorem uniform65_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+3000*τ:=by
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
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>ext0 e rfl
   have pole:=pole.1
   unfold Pole65 at pole
   have bound68:a≤8*a+20*ρ+20:=by clear * - pole;omega
   clear * - ha tt mh yl yh d pol z0 bound68 sz az hrz hru
   by_cases enough:8≤8*a+20*ρ
   ·clear * - ha mh yl yh pol bound68 enough
    omega
   have cases68:8*a+20*ρ=0∨8*a+20*ρ=4:=by clear * - d enough;omega
   rcases cases68 with hz|hz
   ·have aa:a=0:=z0 (by omega)
    omega
   ·have choices:a=3∨a=8∨a=13∨a=18∨a=23:=by clear * - ha hz bound68;omega
    clear * - choices hz tt sz pol yl yh az hrz hru mh
    rcases choices with rfl|rfl|rfl|rfl|rfl <;> omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 have hy:=yu (by omega)
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip72 s (by omega) (by omega) rfl (by omega) (by omega) pol' pole (by omega)
 by_cases de:8*a+20*ρ-8*τ=0
 · obtain ⟨hH,ho⟩:=pos (by omega) de
   have tiny68:2*a≤τ:=by
    by_contra! large
    have steps:=s.law64 (by omega) (by omega)
    have aa:3≤a:=by clear * - big large;omega
    have th:3≤t:=by clear * - hH tt hy aa;omega
    apply steps.stop3 (by omega) (by clear * - aa de big hy;omega)
      (by clear * - hH de big hy ha;omega) (by omega) (by omega) _ th _
    ·unfold levelBudget64
     clear * - de aa th big hy
     omega
    ·unfold root1
     clear * - de tt hH big large hy
     omega
   have gap69:a=2→128≤τ:=by clear * - dv de big;omega
   have edge71:a=2→H=2→256≤τ:=by clear * - dv de big tt hy hru;omega
   clear * - edge71 gap69 de hH ho cc hy big ha tiny68
   by_cases odd:a%2=1
   ·omega
   rcases (show a=0∨a=2∨4≤a by clear * - ha odd;omega) with h|h|h <;> omega
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 have h:=ample65 big (by omega) good pol' (by omega) cc
 clear * - h;omega
theorem certUniform65 {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=4):
 CheckCut72 ⟨511000,150000,-238000,0,3000,0,0⟩ steep69 h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=level.trans dv
 interval_cases k
 ·have c:=uniform65_0 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_1 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_2 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_3 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_4 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
theorem payUniform65 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckCut72 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=4):
 Rate.paid steep69 4084340 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certUniform65 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxHeartbeats 3000000
theorem payEarly68 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l j:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckTape68 p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=1∨h=2) (jl:l=5):
 Rate.paid corrected65 3996640 W n0 n1 v den E i m:=by
 subst l
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid
 rcases level with rfl|rfl
 ·have data:=invoice _ _ (certOne68 (j:=j) trivial)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 rcases (show j=0∨j=1∨2≤j by omega) with sj|sj|sj
 ·have data:=invoice _ _ (certFirst68 sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 ·have data:=invoice _ _ (certSecond68 sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 ·have data:=invoice _ _ (certLater68 sj)
  simp only[Rate.total,Mix.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end

section
set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay9b {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1≤l∧l≤2) (infty:A+4*R≤W-4):
 Rate.paid marked70 4293300 W n0 n1 v den E i m:=by
 rcases (show l=1∨l=2 by omega) with h₁|h₂
 ·exact pay9b1 b invoice level h₁ infty
 exact pay9b2 b invoice level h₂ infty
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end

set_option linter.all false

section UnitBetaJoint62
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open BetaKernel.NativeTypes B6444Field B6444Jet B6445Zero
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}
theorem jointBound62 (F:NativeRootLevel data) (five:F.j=5) :
    3*(∑ i:I, sourceOrder data (nativeDomainEmbedding i)) ≤ (data.source.natDegree:ℤ)+4550:=by
 let u:=F.d0.map jK
 let v:=F.e0.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.d_nonzero
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.e_nonzero
 have cop:IsCoprime u v:=F.reduced.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+8192:=by
  have hh:=data.degree_d
  rw[F.numerator,F.denominator,five,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  norm_num at hh
  omega
 obtain ⟨P,b,f,ju,ev,src⟩:=make_split60 _ u v (Ndom.map jK) un vn cop sz B6445Zero.split60
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,F.denominator,F.numerator,five,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,←pow_mul,←pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<sourceOrder data (nativeDomainEmbedding i)
 let R:=A.map nativeDomainEmbedding
 have joint:Joint P R:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:= (Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hn:data.source.map jK≠0:=by rw[←he];exact f.un
  have hr: (data.source.map jK).eval (nativeDomainEmbedding i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (nativeDomainEmbedding i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from locator_root i,map_zero]
  have z:=hr
  rw[←he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (nativeDomainEmbedding i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine ⟨j,hr,?_⟩
  intro ve
  obtain ⟨a,b,eq⟩:=cop
  have h:=congrArg (Polynomial.eval (nativeDomainEmbedding i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have bd:=Narrow62.finish_joint62 _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,sourceOrder data (nativeDomainEmbedding i))≤(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ ≤ ∑ i:I,if 0<sourceOrder data (nativeDomainEmbedding i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    ·unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (nativeDomainEmbedding i)
    exact le_of_not_gt ht
   _ = _:=by rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaJoint62

section UnitBetaResult60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:3*A+8*R+S-8*U≤3*W-8):
 Rate.paid corrected65 3996640 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes B6407NativePlace.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
def level (F:NativeRootLevel data) (D₁:Lab data g):ℕ:=if 2≤F.j then D₁.j else 5
noncomputable def amount (F:NativeRootLevel data) (D₁:Lab data g) (x:L):ℤ:=
 if level F D₁≤4 ∨ D₁.j≤1 then D₁.fee x else 0
theorem ofSite {F:NativeRootLevel data} {D₁:Lab data g} {x:L}
 {k:ℕ} {a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with hh
 ·exact B
 have h : ¬level F D₁≤4 := fun u => hh (Or.inl u)
 exact ⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain ⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact ⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e)⟩
theorem label (F:NativeRootLevel data) (D₁:Lab data g)
 (h:level F D₁≤4):2≤F.j∧level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem po_node (P:Fld[X]) (i:I):
 po P (nativeDomainEmbedding i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show nativeDomainEmbedding i=jK (BinaryIRSProfile.domain i) from rfl,
  ←eq_rootMultiplicity_map (jK).injective]
theorem grid (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L) (h:level F D₁≤4):
 Floor60 (level F D₁) (zz (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x))
 (tt (po q x) (tauOrder data x) (sourceOrder data x)) (D₁.fee x):=by
 obtain ⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem feeSum (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈betaPlaceSet data,amount F D₁ x)≤0:=by
 by_cases h:level F D₁≤4 ∨ D₁.j≤1
 ·simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X]) (cover:f.roots.toFinset⊆betaPlaceSet data):
    f.rootMultiplicity x=0:=by
   rw[←count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:tauOrder data x=0:=by
   have no:¬0<tauOrder data x:=fun hp=>hx (by
    have u:=(mem_betaRoots data x).mpr hp
    simp only[betaPlaceSet,Finset.mem_union];tauto)
   have nn:0≤tauOrder data x:=Int.natCast_nonneg _
   omega
  rcases h with h|h
  ·have f:=grid F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po leadingOrder sourceOrder ROrder ord at f
   rw[miss,miss,miss,miss,miss] at f
   ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.miss
   all_goals intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
  have f:=early_lower68 c qn D₁ x
  rw[empty] at f
  unfold zz tt po leadingOrder sourceOrder ROrder ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases (by omega:D₁.j=0∨D₁.j=1) with e|e
   ·simpa using f.first e
   ·simpa using f.second e
  all_goals intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:NativeRootLevel data) (J J₄:Finset I):Prop where
 cap:∀ i,D.k i≤3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1∧2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) ∨
   (D.k i=2∧1≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→i∈J
 hit₄:∀ i,D.k i=1→2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)→
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)→
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0→i∈J₄
def mark (J:Finset I) (i:I):ℤ:=if i∈J then 1 else 0
def sample (F:NativeRootLevel data) (D₁:Lab data g) (x:L) (k:ℕ) (a b:ℤ):Prop:=
 Site k (level F D₁) (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) a b
theorem atNode (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 sample F D₁ (nativeDomainEmbedding i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain ⟨liftY,_,_,_,row,hH3,hpole3,_⟩:=
  native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):nodeLeading D i=1∧0<nodeROrder data i:=
  native_positive_at_three data G i hk (M.prim i)
 obtain ⟨hL,h0,h3,_⟩:=local_node_lower row (M.cap i) pos hH3 hpole3
 have one:=data.k1_lower42 i liftY G.middle row
 have enter (ha:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1≤ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
   (ht:4≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j≤2 then 16 else 32)≤q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear * - ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(high_order42 F sm).trans (F.order_divides (nativeDomainEmbedding i))
  rw[node_tau_mapped] at div
  unfold nodeTau at div
  clear * - ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<tauOrder data (nativeDomainEmbedding i)):
   po Ndom (nativeDomainEmbedding i)=sourceOrder data (nativeDomainEmbedding i):=by
  rw[po_node,node_source_mapped,(locator_simple44 i).2,Nat.cast_one]
  rw[node_tau_mapped] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (nativeDomainEmbedding i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (nativeDomainEmbedding i)
 unfold sample
 apply ofSite
 simp only[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_source_mapped,po_node] at R fl ⊢
 rw[node_middle_mapped D G.middle]
 refine makeNode row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (node64 G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear * - ha;omega⟩) (middle_mult44 i G.middle hh)
   (enter (by omega) hh ht)
  simp[mark,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear * - ha;omega⟩) (middle_mult44 i G.middle hh)
   (enter ha hh (by omega))
  simp[mark,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear * - ha;omega) (middle_mult44 i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[mark,v]
 ·intro hk ha hh hu
  exact k2top i hk (M.prim i) (by clear * - ha;omega) (middle_mult44 i G.middle hh) (u0 i hu)
theorem outside (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) (x:L) (out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain ⟨liftY,_,row,hpole⟩:=
  native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':tauOrder data x=0→ROrder data x<0 →
   BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold tauOrder at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain ⟨hD,ho,he⟩:=local_exterior_lower row hpole'
 have check (ht:0<tauOrder data x):po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (map_locator_at x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply ofSite
 rw[exterior_middle_eq D G.middle x out]
 exact makeOutside row hpole' (native62 G x liftY row) hD ho (fun i j k=>(he i j k).1) (exterior64 G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem sum_node (D:KerD45Data) (cap:∀ i,D.k i≤3) (w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3≤D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3≤D.k i by omega]
 have hc0:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold KerD45Data.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold KerD45Data.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=> 3≤ D.k i).card=D.n3:=by
  unfold KerD45Data.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem sum_pen (D:KerD45Data) (w:Rate):
 (∑ i:I,w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i)))=
  w.e*(nativeExceptionalTwoSites D).card:=by
 have pt (i:I):w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))=
   if D.k i=2∧(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[node_leading_mapped]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.g2_ne_zero
  unfold Rate.pen nodeLeading
  simp only[Polynomial.IsRoot] at mult
  have cond:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
    (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear * - mult;omega
  simp only[cond]
 simp only[pt,←Finset.sum_filter,nativeExceptionalTwoSites,Finset.sum_const,nsmul_eq_mul]
 ring
theorem sum_mark (J:Finset I):(∑ i:I,mark J i)=(J.card:ℤ):=by
 simp[mark,←Finset.sum_filter]
theorem aggregate (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 Total F.order (level F D₁) (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,amount F D₁ x,
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.order_divides _)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (F.order_divides x)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem data68 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (m:0<tauOrder data x → po Ndom x=sourceOrder data x) :
 EarlyInfo68 D₁.j (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
   (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) := by
 have eq (e:D₁.j≤1) : amount F D₁ x=D₁.fee x := by
  exact if_pos (Or.inr e)
 have f:=early_lower68 c qn D₁ x
 refine ⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_⟩
 · intro h; rw[eq (by omega)]; exact f.first h
 · intro h; rw[eq (by omega)]; exact f.second h
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.early68 D₁ (Int.natCast_nonneg _) hr
 refine ⟨b.parity,?_,?_,b.shifted⟩
 · intro h; rw[eq (by omega)]; exact b.first h
 · intro h; rw[eq (by omega)]; exact b.second h

def CheckTape72 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole72 a H ρ τ → EarlyInfo68 j a ρ τ y t φ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)

def TotalTape72 (h:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),CheckTape72 p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

theorem aggregate65 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 TotalTape72 F.order (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,excess65 F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess65 F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (excess65 F.order (tauOrder data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.order_divides _) (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_middle_mapped D G.middle]
   exact h) (data68 F D₁ c G.qNonzero _ (by
    intro ht
    have site:=atNode F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[po_node,(locator_simple44 i).2,Nat.cast_one]
    exact (hy.trans (if_pos ht)).symm))
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=native_beta_exterior_orders_and_pole_bounds data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[exterior_middle_eq D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=test site (F.order_divides x) pole (data68 F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (map_locator_at x hout),Nat.cast_zero]
   unfold sample at site
   exact ((site.out rfl).2.1 ht).symm))
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem payJoint15 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (five:F.j=5) (three:level F D₁=3):
 Rate.paid steep69 4084340 (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 have bnd:Bounds (betaWeight D) (D.gj 2).natDegree (spatialDegree data.R)
  (∑ x∈s,middleOrder D x) (∑ x∈s,sourceOrder data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ))) (∑ x∈s,amount F D₁ x):=
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩
 have levelEq:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
 let b:=mix15
 let w:=steep69
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+1237542*sourceOrder data (nativeDomainEmbedding i):=
  node15 (atNode F D₁ c G M i) (M.cap i) levelEq (F.order_divides _) three (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_middle_mapped D G.middle]
   exact h)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=native_beta_exterior_orders_and_pole_bounds data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[exterior_middle_eq D G.middle x hout]
   exact raw72
  exact outside15 (outside F D₁ c G x hout) levelEq (F.order_divides x) three pole
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,1237542*sourceOrder data (nativeDomainEmbedding i))=
   1237542*∑ i:I,sourceOrder data (nativeDomainEmbedding i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     1237542*(∑ i:I,sourceOrder data (nativeDomainEmbedding i)):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact cost15 bnd (jointBound62 F five) all
end
section
section
def other (D:KerD45Data):Prop:=
 282207*1000000≤1000000*betaWeight D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)
private theorem tall_order64 (F:NativeRootLevel data) (h:6≤F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:NativeRootLevel data) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (no:¬other D):
 (F.j≤2 ∧ (Rate.paid corrected65 3996640
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card ∨
   Rate.paid marked70 4293300
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card)) ∨
 (¬F.j≤2 ∧ (Rate.paid tall 4066110
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card ∨
   Rate.paid steep69 4084340
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card)):=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨A₁,R₁,H₁,Y₁,s₁,U₁,C₁,B₁,b₁,strong⟩:=aggregate65 F T c G M p0 m21
 have invoice₁:∀ (p:Mix) (r:Rate),Check65 p r F.order (level F T)→
    r.total (p.eval (8*A₁+20*R₁-8*(262144+U₁)) H₁ A₁ Y₁ (262144+U₁) C₁ B₁) D.n0 D.n1 D.n3
     (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=
   fun p r h=>strong p r (fun x dv _ _=>h x dv)
 by_cases sm:F.j≤1
 ·left
  have h:(F.order:ℤ)=1∨(F.order:ℤ)=2:=by
   unfold NativeRootLevel.order
   interval_cases F.j<;>decide
  refine ⟨by omega,?_⟩
  left
  exact payEarly68 b₁ (fun p r g=>strong p r (fun x dv pole i=>g x dv pole.1 i)) h (by simp only[level,ite_eq_right (by omega:¬2≤F.j)])
 have cap:level F T≤4:=by rw[level,ite_eq_left (by omega:2≤F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[NativeRootLevel.order,four];rfl
  refine ⟨by omega,?_⟩
  by_cases active:level F T≤2
  ·right
   rcases b₁.alt with h0|h1
   ·by_cases ll:level F T=0
    ·exact pay9a b₁ invoice₁ h ll h0
    exact pay9b b₁ invoice₁ h (by omega) h0
   by_cases ll:level F T=0
   ·exact pay10 b₁ invoice₁ h ll h1
   exact pay10b b₁ invoice₁ h (by omega) h1
  left
  rcases b₁.alt with h0|h1
  ·exact pay0 b₁ invoice₁ h (by omega) h0
  exact pay1 b₁ invoice₁ h (by omega) h1
 have notSmall:¬F.j≤2:=by omega
 right
 refine ⟨notSmall,?_⟩
 obtain ⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=aggregate F T c G M p0 m21
 have div8:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 (by omega:3≤F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 ·left;exact payu0x8hi b invoice div8 z
 by_cases one:level F T=1
 ·left;exact payu1x8hi b invoice div8 one
 by_cases two:level F T=2
 ·left;exact payu2x8hi b invoice div8 two
 by_cases eight:F.j=3
 ·have h:(F.order:ℤ)=8:=by rw[NativeRootLevel.order,eight];rfl
  left;exact payhigh8L34 b invoice h (by omega)
 by_cases lev:F.j=4
 ·have h:(F.order:ℤ)=16:=by rw[NativeRootLevel.order,lev];rfl
  left;exact payhigh16L34 b invoice h (by omega)
 by_cases u:level F T=3
 ·by_cases five:F.j=5
  ·right;exact payJoint15 F T c G M p0 m21 five u
  right;exact payu3x64hi b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) (tall_order64 F (by omega)) u
 have fourL:level F T=4:=by omega
 by_cases five:F.j=5
 ·have h:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
  left;exact payhigh32L4 b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) h fourL
 right;exact payUniform65 b₁ (fun p r h=>strong p r (fun x dv pole _=>h x dv pole)) (tall_order64 F (by omega)) fourL
end
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaResult60

section UnitBetaClose62
section
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open P64LineOrder B6402HardFactor B6402MixedDegree B6407Table4Common B6407NativePlace
open B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem reduced_den_le_weight {u₀ u₁:I→Fld} {q:ℕ}
  (f:Model u₀ u₁ q) (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by
 have part:=factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 omega
/-  We only request the credit on the sites that use a high multiplicity of Q.
The degree budget then fits inside the fixed cap selected before specialization. -/
private theorem limit60 {D:KerD45Data} {p Q r:Fld[X]}
  (G:PlaceInputs D p Q r) (T:Finset I) (wf:D.W_F≤5634299+T.card)
  (ht:∀ i∈T,1≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
  (J:Finset I) (sep:Disjoint J T) (b:ℕ)
  (many:∀ i∈J,b≤Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b≤1440000:=by
 have limits:=sum_multiplicities_le_degree Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at limits
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) limits
 simp only[Nat.cast_id,mul_one] at points
 have qdeg:2*Q.natDegree≤(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[← natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.natDegree_gj_le 2
 have f1:=D.natDegree_gj_le 1
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree≤ D.W_F+1-3145725 at f1
 omega
private def shared70:J60.Rate:=⟨9056000,4527000,4506000,445000,232000,0,708000⟩
private def shared65:J60.Rate:=⟨6436220,3094166,4405326,977347,53770,244900,162972⟩
private theorem route72 {w n₀ n₁ n₃ tau E f r:ℤ}
 (hn:0≤n₀) (hm:0≤n₁) (cap:n₃≤89563) (he:0≤E) (hf:0≤f) (hr:0≤r)
 (paid:J60.Rate.paid J60.tall 4066110 w n₀ n₁ n₃ tau E f r ∨
       J60.Rate.paid J60.steep69 4084340 w n₀ n₁ n₃ tau E f r):
 (tau≤260000 ∧ J60.Rate.paid J60.tall 4066110 w n₀ n₁ n₃ tau E f r) ∨
 J60.Rate.paid J60.steep69 4084340 w n₀ n₁ n₃ tau E f r:=by
 rcases paid with h|h
 ·by_cases small:tau≤260000
  ·exact Or.inl ⟨small,h⟩
  right
  simp only[J60.Rate.paid,J60.tall,J60.steep69] at h ⊢
  omega
 ·exact Or.inr h
theorem beta_direct_close_6430 {u₀ u₁:I→Fld} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5661500) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)≤314489000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518750)
  (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤318450000+1145*count f.k 3)
  (ev38:exceptionalCount f+3*(three f).card≤268689)
  (deriv:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<329650001+1053*count f.k 3)
  (h01:count f.k 0+count f.k 1≤259375)
  (hEn3:exceptionalCount f+(three f).card≤268689)
  (hn3:(three f).card≤89563)
  (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  {z:Fld} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (p0:s.P0=0) (m21:s.M21≠0)
  {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have capD: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ cap i
 have sc:=same_counts d cap
 have hwt:betaWeight d.D=(f.WF:ℤ)-5242874:=by
  unfold betaWeight;rw[d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have htau_le:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=reduced_den_le_weight f den red
 have hthree_eq:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=native_root_level_exists data
 let threshold:=if F.j≤2 then 16 else 32
 let chosen (U:Finset I):Finset I:=U.filter (fun i=>threshold≤Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=chosen (eligible46 f)
 let J₄:=chosen (tightOnes54 f)
 have threeQ (i:I) (hi:i∈three f):1≤Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_,_⟩:=native_beta_node_orders_k3 data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear * - y h w;split_ifs at y<;>omega
 have w:d.D.W_F≤5634299+(three f).card:=by
  rw[d.weight,hthree_eq]
  have u:=hn3;rw[hthree_eq] at u;clear * - deriv u;omega
 have budget (U:Finset I) (subU:U⊆eligible46 f):
   (chosen U).card≤(if F.j≤2 then 2 else 1)*min 45000 U.card:=by
  have sub:(chosen U).card≤U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (chosen U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact (by decide:(2:ℕ)≠3) ((mem_thinTwos46.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((mem_shallowOnes.mp a).1.symm.trans k)
  have few:=limit60 G (three f) w threeQ (chosen U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear * - few sub;split_ifs at *<;>omega
 have b1:J.card≤(if F.j≤2 then 2 else 1)*(selected46 f).card:=by
  rw[selected46_card];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card≤(if F.j≤2 then 2 else 1)*(tightMarked54 f).card:=
  (budget (tightOnes54 f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ tightMarked54_bound)
 have M:J60.Marks F J J₄:=by
  refine ⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (hit_shallowOnes45 d i k G.middle a (by clear * - b;omega))
   ·exact Finset.mem_union_left _ (hit_thinTwos46 d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨hit54 d i k G.middle a b c,t⟩
 have raw:=J60.choose F G M p0 m21 no
 have exc:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw
 rcases raw with ⟨sm,raw⟩ | ⟨sm,raw⟩
 ·rcases raw with raw|raw
  ·have common:J60.Rate.paid shared65 3996640 ((f.WF:ℤ)-5242874)
     (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
     (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,shared65,J60.corrected65,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   have hpass:UnifiedPayer42.AffinePassFor f den.natDegree false:=
    UnifiedPayer42.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) common
   exact UnifiedPayer42.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (UnifiedPayer42.surplus_of_affine hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid shared70 4293300 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,shared70,J60.marked70,ite_eq_left sm] at raw b1 b2 ⊢
    omega
   have hpass:MarkedPayer70.AffinePassFor f den.natDegree false:=
    MarkedPayer70.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[selected46_card]; exact_mod_cast min_le_left (45000:ℕ) (eligible46 f).card) common
   exact MarkedPayer70.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (MarkedPayer70.surplus_of_affine hq f wfLo height cap den red hpass)
 ·have size72:(count f.k 3:ℤ)≤89563:=by
   clear * - ev38 hthree_eq
   omega
  rcases route72 (Int.natCast_nonneg _) (Int.natCast_nonneg _) size72 (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) raw with ⟨short72,raw⟩|raw
  ·have common:J60.Rate.paid J60.tall 4066110 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.tall,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:TallPayer52.AffinePassFor f den.natDegree false:=
    TallPayer52.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[selected46_card]; exact_mod_cast min_le_left (45000:ℕ) (eligible46 f).card) short72 common
   exact TallPayer52.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (TallPayer52.surplus_of_affine hq f wfLo height cap den red hpass)
  ·have common:J60.Rate.paid J60.steep69 4084340 ((f.WF:ℤ)-5242874)
    (count f.k 0) (count f.k 1) (count f.k 3) den.natDegree (exceptionalCount f)
    (selected46 f).card (tightMarked54 f).card:=by
    clear * - raw b1 b2 sm
    simp only[J60.Rate.paid,J60.steep69,ite_eq_right sm] at raw b1 b2 ⊢
    omega
   have hpass:SteepPayer69.AffinePassFor f den.natDegree false:=
    SteepPayer69.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
     (by rw[← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega)
     (by clear * - wfLo sh69;omega) (by rw[selected46_card]; exact_mod_cast min_le_left (45000:ℕ) (eligible46 f).card) common
   exact SteepPayer69.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
    (SteepPayer69.surplus_of_affine hq f wfLo height cap den red hpass)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end
end UnitBetaClose62
