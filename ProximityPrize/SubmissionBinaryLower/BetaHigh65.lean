import ProximityPrize.SubmissionBinaryLower.BetaPolar63
import ProximityPrize.SubmissionBinaryLower.BetaEven65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

/- The extended pole estimate keeps a controlled even when the third
   entry of the jet budget is minimal and the numerator vanishes. -/
def Pole65 (a ρ τ:ℤ):Prop:=20*(-ρ)≤7*a+16*τ+20
def CheckCut65 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole65 a ρ τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)
def TotalCut65 (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),CheckCut65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

private theorem clip65 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (jl:l=4) (big:64≤τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0≤y) (y1:y≤1)
 (pol:a≤D∨4*a≤D+4*H+16)
 (pole:Pole65 a ρ τ) :
 (a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   14*a≤10*H+3*D+40*y+20-16*τ ∨ (1004≤D∧2*a≤5*D+100)):=by
 by_cases sm:a≤D
 ·exact Or.inl sm
 by_cases h:4*a≤D+12*y
 ·exact Or.inr (Or.inl h)
 have hu:=s.ha
 have tt:=s.intt
 have c:=(s.law64 (by omega) (by omega)).cap (by omega)
   (by clear * - hu sm h big de y1;omega)
   (by clear * - pol sm hu h big de y1;omega) (by omega)
 unfold levelBudget64 at c
 unfold Pole65 at pole
 clear * - pole c de tt y0 y1 big hu
 omega

private theorem ample65 {a H τ y D:ℤ}
 (big:64≤τ) (y1:y≤1) (lo:4≤D) (pol:a≤D∨4*a≤D+4*H+16) (mh:-1≤H)
 (cc:a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   14*a≤10*H+3*D+40*y+20-16*τ ∨ (1004≤D∧2*a≤5*D+100)):
 890553≤505000*D+100000*H-140000*a+6000*τ:=by
 omega
theorem uniform65_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 818064*(a%2)≤505000*(8*a+20*ρ-8*τ)+100000*H-140000*a+6000*τ+7132035+150352*i+910372*m:=by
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
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh d cc hy pol' ha hn mn good
 omega
theorem uniform65_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 818064*(a%2)≤505000*(8*a+20*ρ-8*τ)+100000*H-140000*a+6000*τ+3528589+150352*i+910372*m:=by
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
   omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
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
   have top:τ≤255:=by clear * - ha hn mn mh de big hy hH no tip tt;omega
   have branches:τ=64∨τ=128∨τ=192:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl
   · have pick64:a=3∨a=13:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl <;> omega
   · have pick64:a=7∨a=17∨a=27:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl <;> omega
   · have pick64:a=1∨a=11∨a=21∨a=31∨a=41:=by clear * - ha compact64 pattern64;omega
     rcases pick64 with rfl|rfl|rfl|rfl|rfl <;> omega

 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh ge12 cc hy pol ha hn mn good
 omega
theorem uniform65_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 818064*(a%2)+(if 1≤a then 72489 else 0)≤505000*(8*a+20*ρ-8*τ)+100000*H-140000*a+6000*τ+150352*i+910372*m:=by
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
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by omega) (by omega)
   clear * - ha hn mn tt de dv big hy hH hru az sz cc pay
   by_contra! no
   have top:τ≤191:=by clear * - no hn mn big hH cc de hy ha pay;omega
   have cases:τ=64∨τ=128:=by clear * - big top dv;omega
   have small:a≤20:=by clear * - no hn mn big hH cc de hy ha pay;omega
   have pattern:(τ-a-5)%10=0:=by clear * - az de hy dv;omega
   rcases cases with rfl|rfl
   · have pick:a=9∨a=19:=by clear * - pattern small ha;omega
     rcases pick with rfl|rfl <;> omega
   · have pick:a=3∨a=13:=by clear * - pattern small ha;omega
     rcases pick with rfl|rfl <;> omega
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 have h:=ample65 big (by omega) good pol' (by omega) cc
 clear * - h hn mn;omega
theorem uniform65_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 818064*(a%2)≤505000*(8*a+20*ρ-8*τ)+100000*H-140000*a+6000*τ-3865897:=by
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
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 818064*(a%2)≤505000*(8*a+20*ρ-8*τ)+100000*H-140000*a+6000*τ:=by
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
   clear * - ha tt mh yl yh d pol z0 do0 pole
   omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 have hy:=yu (by omega)
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases de:8*a+20*ρ-8*τ=0
 · obtain ⟨hH,ho⟩:=pos (by omega) de
   clear * - de hH ho cc hy big ha
   by_cases odd:a%2=1 <;> omega
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 have h:=ample65 big (by omega) good pol' (by omega) cc
 clear * - h;omega
theorem certUniform65 {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=4):
 CheckCut65 ⟨505000,100000,-140000,0,6000,0,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=level.trans dv
 interval_cases k
 ·have c:=uniform65_0 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_1 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_2 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_3 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_4 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payUniform65 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckCut65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=4):
 Rate.paid tall 4033966 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certUniform65 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
