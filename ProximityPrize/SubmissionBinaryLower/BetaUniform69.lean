import ProximityPrize.SubmissionBinaryLower.BetaUniformFirst69
import ProximityPrize.SubmissionBinaryLower.BetaUniformSecond69
set_option linter.all false
set_option Elab.async false

section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

theorem uniform65_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤510640*(8*a+20*ρ-8*τ)+168370*H-253490*a+750*τ-3965149:=by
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
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a H ρ τ):
 771437*(a%2)≤510640*(8*a+20*ρ-8*τ)+168370*H-253490*a+750*τ:=by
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
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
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
 CheckCut65 ⟨510640,168370,-253490,0,750,0,0⟩ steep69 h l:=by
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
 (invoice:∀ (p:Mix) (r:Rate),CheckCut65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=4):
 Rate.paid steep69 4084368 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certUniform65 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
