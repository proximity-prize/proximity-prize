import ProximityPrize.SubmissionBinaryLower.BetaUniformCore69
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
private theorem shortFee3Q64 {a ρ τ y t φ r:ℤ} (big:8≤τ)
 (ha:0≤a) (ht:0≤t) (y0:0≤y) (y1:y≤1) (d:-12≤8*a+20*ρ-8*τ)
 (ff:fee64 r t (levelBudget64 a ρ τ y t)≤φ):
  -r-1≤φ∨2*φ≥t-r-2:=by
 have z:=show 0≤levelBudget64 a ρ τ y t by unfold levelBudget64;omega
 unfold fee64 at ff
 omega
private theorem highFee3Q64 {l:ℕ} {a H ρ τ y t φ:ℤ} (big:8≤τ)
 (ha:0≤a) (he:2*t=a+H+y) (hm:-1≤H) (y0:0≤y) (y1:y≤1) (d:-12≤8*a+20*ρ-8*τ)
 (law:Law64 l a H ρ τ y t φ) (jl:2≤l):
  a≥4*(2*τ-ρ-y) ∨ a-H-y≥2*(2*τ-ρ-y) ∨ 4*a≤8*a+20*ρ-8*τ+12*y ∨
  2*(3*a-2*t-2)≤8*a+20*ρ-8*τ+12*y ∨
  2*(4*a+3*y+4*ρ-2*t-2)≤8*a+20*ρ-8*τ+12*y ∨
  4*(4*τ-y-max 0 (-(a+y+ρ-2*τ))-1)≤8*a+20*ρ-8*τ+12*y:=by
 by_contra! n
 obtain ⟨na,nh,nl,nu,nv,nw⟩:=n
 have q:=law.cap jl na nh nl
 unfold levelBudget64 at q
 omega
theorem cu3x64hi_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+400000*y+3000*τ+70000*φ+7322287+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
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
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu3x64hi_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+400000*y+3000*τ+70000*φ+3640205+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have pay:=s.one rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have start72:-4≤8*a+20*ρ:=by clear * - pos d;omega
   by_cases tight:8*a+20*ρ= -4
   ·have choices:a=2∨a=7:=by clear * - pol tight ha;omega
    rcases choices with rfl|rfl
    ·clear * - tight hn mn mh weak;omega
    ·have at7:5≤H:=(first (by omega)).1 rfl rfl
     have tall7:9≤H:=by clear * - at7 tight hrz tt;omega
     clear * - tight tall7 weak hn mn;omega
   have good:0≤8*a+20*ρ:=by clear * - start72 tight;omega
   clear * - good pol hn mn mh weak
   omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by clear * - big;omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · exact False.elim (zero z)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (by clear * - de;omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have claim:=hard.tip (by omega)
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by clear * - jl;omega)
   unfold root1 at odd
   have lowt:3*a≤2*t+4:=by clear * - tt hH de hy ab;omega
   have left:τ=64∨70500*τ≤217050*a+1532880:=by
    by_cases sm:τ=64
    ·exact Or.inl sm
    right
    have up:128≤τ:=by clear * - sm big dv;omega
    have pat71:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
    clear * - ha tt hn mn hy no lowt paid de up hH weak dv pat71
    by_contra! fail
    have lim71:τ≤384:=by rcases paid with h|h <;> omega
    have small71:τ=128∨τ=192∨τ=256∨τ=320∨τ=384:=by clear * - lim71 dv up;omega
    rcases small71 with rfl|rfl|rfl|rfl|rfl <;> rcases paid with h|h <;> omega
   have right:51*a≤16*τ+94:=by clear * - st de big lowt hy;omega
   have pat:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   have lim:τ<896:=by clear * - left right;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384∨τ=448∨τ=512∨τ=576∨τ=640∨τ=704∨τ=768∨τ=832:=by clear * - dv big lim;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have span:a=3∨a=13:=by clear * - ha right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     rcases span with rfl|rfl <;> omega
   · have span:a=37:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=61:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · have span:a=99:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · have span:a=161:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
 have ge8: -4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge8 pol ab paid
 omega
theorem cu3x64hi_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)+(if 1≤a then 39380 else 0)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+400000*y+3000*τ+70000*φ+155528*i+942184*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨d,pol,pos,tr1,tr2,tr3⟩:=s.d rfl
 have pay:=s.two rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ;grind -ring (liaSteps:=30000)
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
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos de).1 (by clear * - big;omega)
   have hard:=s.hard (by clear * - jl;omega) (by clear * - big;omega) (by clear * - de;omega)
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    have q:=hard.plus (by clear * - jl;omega) aa th
    unfold root1 at q
    clear * - q aa az sz
    omega
   have charge : a = 0 ∨ 1 ≤ i := by
     by_cases z:a=0
     · exact Or.inl z
     exact Or.inr (pay (by omega) (by omega) (by omega))
   have claim:=hard.tip (by omega)
   have he:=hard.third jl
   unfold root2 root1 at he
   have odd:=hard.odd (by clear * - jl;omega)
   unfold root1 at odd
   have lowt:3*a≤2*t+8:=by clear * - tt hH de hy ab;omega
   have left:70500*τ≤217050*a+1365114:=by
    have pat71:(τ-a-5)%10=0:=by clear * - de az hy dv;omega
    clear * - ha tt hn mn hy no lowt paid de big hH weak dv pat71
    by_contra! fail
    have lim71:τ≤128:=by rcases paid with h|h <;> omega
    have small71:τ=64∨τ=128:=by clear * - lim71 dv big;omega
    rcases small71 with rfl|rfl <;> rcases paid with h|h <;> omega
   have right:51*a≤16*τ+150:=by clear * - st de big lowt hy;omega
   have pat:(τ-a-5)%10=0:=by clear * - de az hy dv;omega
   have lim:τ<896:=by clear * - left right;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384∨τ=448∨τ=512∨τ=576∨τ=640∨τ=704∨τ=768∨τ=832:=by clear * - dv big lim;omega
   rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have span:a=19:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=43:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=57:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=81:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · have span:a=119:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · have span:a=143:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · have span:a=181:=by clear * - left right pat;omega
     clear * - span tt hn mn hy weak no lowt paid hH de st sz pl odd he pay rz claim
     subst a;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem cu3x64hi_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+400000*y+3000*τ+70000*φ-3965149:=by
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
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 clear * - ha tt mh hn mn hy weak no big d pol ab paid
 omega
theorem cu3x64hi_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=3) (pole:Pole72 a H ρ τ):
 771437*(a%2)≤511000*(8*a+20*ρ-8*τ)+150000*H-238000*a+400000*y+3000*τ+70000*φ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 have f:=s.fl (by clear * - jl;omega)
 have pl:=f.u jl
 have weak:-1≤φ:=by clear * - pl;omega
 by_cases zero:τ=0
 · subst τ
   have alt72:=pole.2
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
   clear * - dd d ha pole mh pol weak yl yh tt alt72
   by_cases enough:8≤8*a+20*ρ
   ·clear * - enough pol mh weak yl yh pole;omega
   have d4:8*a+20*ρ=4:=by clear * - d dd enough;omega
   rcases pol with sm|sm
   ·have a3:a=3:=by clear * - d4 sm yh ha;omega
    omega
   ·have aa:a≤14:=by clear * - alt72 d4 sm;omega
    clear * - aa sm d4 weak tt yl yh mh
    omega
 have az:=f.az (by clear * - jl;omega)
 have sz:=f.sz (by clear * - jl;omega)
 have rz:=f.rz (by clear * - jl;omega)
 have extra:=s.extra rfl
 have big:64≤τ:=by clear * - dv ht zero;omega
 have hy:=yu (by clear * - big;omega)
 have law:=s.law64 (by clear * - jl;omega) (by clear * - big;omega)
 have ht0:0≤t:=by clear * - tt ha mh hy;omega
 have dd:-12≤8*a+20*ρ-8*τ:=by clear * - d;omega
 have py:0≤y:=by clear * - hy;omega
 have yy:y≤1:=by clear * - hy;omega
 have paid:=shortFee3Q64 (by clear * - big;omega) ha ht0 py yy dd (law.three jl)
 simp only [root2,root1] at paid
 have paid : -(a+y+ρ-2*τ)-3*t-4≤4*φ ∨ t-(a+y+ρ-2*τ)-8≤8*φ:=by
  clear * - paid;omega
 have hh:=clip72 s (by omega) (by omega) rfl py yy (by clear * - pol hy big d;omega) pole (by omega)
 by_contra! no
 have ab:4*a≤8*a+20*ρ-8*τ+12*y ∨ 2*a≤2*(H-a)+8*a+20*ρ-8*τ+4+14*y:=by
  clear * - ha tt mh hn mn hy weak no hh big d pol paid
  rcases hh with h|h|h|h|h <;> omega
 by_cases de:8*a+20*ρ-8*τ= 0
 · have hH:=(pos (by clear * - big;omega) de).1
   have st:2≤a→3≤t→3*t+(a+y+ρ-2*τ)≤4:=by
    intro aa th
    by_contra! n
    apply law.stop3 (by clear * - jl;omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy hH;omega)
       (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th (by unfold root1;clear * - n az sz;omega)
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have par:a%2=0:=by clear * - de az hy dv;omega
   have lowt:3*a≤2*t+2:=by clear * - tt hH de hy ab;omega
   have left:70500*τ≤217050*a+389099:=by
    clear * - ha tt hn mn hy no lowt paid de big hH weak dv par
    rcases paid with h|h <;> omega
   have right:51*a≤16*τ+70:=by clear * - st de big lowt hy;omega
   have pat:(τ-a-0)%10=0:=by clear * - de az hy dv;omega
   have lim:τ<320:=by clear * - left right;omega
   have vals:τ=64∨τ=128∨τ=192∨τ=256:=by clear * - dv big lim;omega
   rcases vals with rfl|rfl|rfl|rfl
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
   · clear * - left right pat;omega
 have ge16: 4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 clear * - ha tt mh hn mn hy weak no big ge16 pol ab paid
 omega
theorem certu3x64hi {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=3):
 CheckCut72 ⟨511000,150000,-238000,400000,3000,0,70000⟩ steep69 h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=dvd_trans level dv
 interval_cases k
 ·have c:=cu3x64hi_0 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_1 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_2 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_3 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=cu3x64hi_4 row dw jl pole;simp [steep69,Rate.pen,Rate.node,Mix.eval];omega
theorem payu3x64hi {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckCut72 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=3):
 Rate.paid steep69 4084340 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certu3x64hi level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
