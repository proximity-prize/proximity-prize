import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
theorem chigh32L4_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤502000*(8*a+20*ρ-8*τ)+145300*H-161300*a-35300*τ+56000*max 0 (τ-32)+7150963+148118*i+912788*m:=by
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
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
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
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤502000*(8*a+20*ρ-8*τ)+145300*H-161300*a-35300*τ+56000*max 0 (τ-32)+3537954+148118*i+912788*m:=by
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
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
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
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)+(if 1≤a then 72680 else 0)≤502000*(8*a+20*ρ-8*τ)+145300*H-161300*a-35300*τ+56000*max 0 (τ-32)+148118*i+912788*m:=by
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
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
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
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤502000*(8*a+20*ρ-8*τ)+145300*H-161300*a-35300*τ+56000*max 0 (τ-32)-3881740:=by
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
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤502000*(8*a+20*ρ-8*τ)+145300*H-161300*a-35300*τ+56000*max 0 (τ-32):=by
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
   unfold Pole65 at pole
   clear * - pole ha tt mh yl yh d pol z0 do0 az sz hrz
   omega
 have big:32≤τ:=by clear * - dv ht zero;omega
 rw[max_eq_right (by omega:0≤τ-32)]
 have hy:=yu (by omega)
 have pol68:a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy big;omega
 have cc68:=clip68 s (by omega) (by clear * - dv big;omega) rfl (by omega) (by omega) pol68 pole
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
 CheckCut65 ⟨502000,145300,-161300,0,-35300,56000,0⟩ tall h l:=by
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
 (invoice:∀ (p:Mix) (r:Rate),CheckCut65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=32) (jl:l=4):
 Rate.paid tall 4050754 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certhigh32L4 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
