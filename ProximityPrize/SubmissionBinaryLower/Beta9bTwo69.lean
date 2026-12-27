import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option linter.all false
set_option Elab.async false
section ProofsBeta9bOne69
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c9b1_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+800*H-296*a+222*y-806*τ+915*max 0 (τ-4)+407*φ+9056:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;grind -ring
   by_cases hτ:τ=0
   · subst τ;grind -ring
   have yp:y=1:=hy.trans (if_pos (by omega))
   have pol0:=s.polar63 (by decide) (by omega)
   norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at pol0
   have ap:a%2=0:=by have:=f.az j.1;grind -ring
   by_cases pr:8≤τ
   ·have fee:=shared9bfirstFee69 s lev69 (by omega) mh (by omega) (by omega) pl pr
    clear * - fee pr mh ha pol0 de0 yp tt ap pl
    grind -ring
   have small:τ=4:=by grind -ring
   subst τ;have f0:=f.s lev69;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;grind -ring
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;grind -ring
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;grind -ring
 clear * - big ha ht mh hy pol pl;grind -ring
theorem c9b1_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+800*H-296*a+222*y-806*τ+915*(if τ=8 then τ else max 0 (τ-4))+407*φ+4527+116*i:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;grind -ring
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;grind -ring
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy;grind -ring
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small;grind -ring
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;grind -ring
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;grind -ring
   subst a
   subst l
   have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
   clear * - hn pay ha hi tt hh dv faz fs bpar bsl;grind -ring
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de2;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn pay de2;grind -ring
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   have px:=shared9bfirstFee69 s lev69 (by omega) mh (by split_ifs at hy <;> omega) (by split_ifs at hy <;> omega) pl
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par px
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null:τ=0
   ·subst τ;grind -ring
   have hi:12≤τ:=by clear * - hn pay ht dv small eight null;grind -ring
   have fee:=px (by omega)
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;grind -ring
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;grind -ring
   subst a;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;grind -ring
 clear * - hn pay big ha ht mh hy pol pl;grind -ring
theorem c9b1_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+800*H-296*a+222*y-806*τ+915*(if τ=8 then τ else max 0 (τ-4))+407*φ+116*i:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;grind -ring
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;grind -ring
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;grind -ring
     subst a;have:=pos de3;have:=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - hn pay ht dv hτ0 hτ4;grind -ring
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by grind -ring
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;grind -ring
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;grind -ring
   subst a
   subst l
   have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
   clear * - hn pay ha hi tt hpos dv faz fs bpar bsl;grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;grind -ring
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;grind -ring
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy;grind -ring
   have az:=f.az j.1
   have hiFee:=shared9blong_fee68 s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by grind -ring
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   · rw[if_pos h8];grind -ring
   have h12:12≤τ:=by grind -ring
   have fee:=hiFee (by omega)
   clear * - hn pay bound h12 ha hy1 fee tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5]
   by_cases zero:τ=0
   · have aa:a≤8:=(pol.resolve_right (by omega)).2.trans de5.le
     subst τ;grind -ring
   have node:=s.double63 (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4≤τ:=by grind -ring
   have ah:a≤H+1:=by grind -ring
   by_cases h4:τ=4
   · have hH:1≤H:=by
       by_contra! he
       have a1:a=1:=by grind -ring
       clear * - hn pay de5 h4 a1
       grind -ring
     grind -ring
   have hi:8≤τ:=by grind -ring
   have fee:=shared9bfirstFee69 s lev69 (by omega) (by omega) (by omega) (by omega) pl hi
   clear * - hn pay fee mh ah tt de5 hy1 pl ha hi
   split_ifs <;> omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=doubleTwelve70 s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;grind -ring
   rw[max_eq_right (by omega)]
   grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6;grind -ring
 have sharp:=s.double63
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c9b1_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+800*H-296*a+222*y-806*τ+915*max 0 (τ-4)+407*φ-4506:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have even70:=f.az j.1
 have fs70:=f.s lev69
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 · subst τ;grind -ring
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;grind -ring
   grind -ring
 by_cases he8:τ=8
 · subst τ;grind -ring
 have h12:12≤τ:=by grind -ring
 by_cases big:24≤τ
 · have fee:=shared9blong_fee68 s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - fee yp tt d big mh
   grind -ring
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> grind -ring
theorem c9b1_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 445*(a%2)≤437*(8*a+20*ρ-8*τ)+800*H-296*a+222*y-806*τ+915*(if τ=8 then τ else max 0 (τ-4))+407*φ:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 have early:=shared9bfirstFee69 s lev69 (by omega) (by omega) yl yh pl
 have large:8≤τ→0≤8*a+20*ρ-8*τ→
   445*(a%2)≤437*(8*a+20*ρ-8*τ)+800*H-296*a+222*y-806*τ+915*(if τ=8 then τ else max 0 (τ-4))+407*φ:=by
  intro hot dn
  have h0:=yu (by omega)
  have fee:=early hot
  have ah:a≤8*a+20*ρ-8*τ+H:=by clear * - h0 pol dn mh;grind -ring
  by_cases hh:τ=8
  ·rw[ite_eq_left hh]
   clear * - ah h0 fee ht ha tt dn pl mh hot
   grind -ring
  rw[ite_eq_right hh,max_eq_right (by omega)]
  have top:12≤τ:=by clear * - hot hh dv;grind -ring
  clear * - ah h0 fee ha tt dn top pl mh dv
  by_contra bad
  have low:7≤t:=by grind -ring
  have high:t≤11:=by grind -ring
  have steps:τ=12∨τ=16:=by grind -ring
  have rlow: -3≤ρ:=by grind -ring
  have rhigh:ρ≤0:=by grind -ring
  rcases steps with rfl|rfl <;> interval_cases ρ <;> first | omega | (interval_cases t <;> omega)
 by_cases h8:8≤τ
 ·exact large h8 d
 have cases:τ=0∨τ=4:=by clear * - ht h8 dv;grind -ring
 clear large
 rcases cases with rfl|rfl
 ·have ex:=ep.2.2.1
  have fs69:=f.s lev69
  clear * - ha mh yl yh d pol ex pl az tt do0 fs69
  norm_num
  by_cases big:8≤8*a+20*ρ
  ·by_cases enough:12≤8*a+20*ρ
   ·grind -ring
   have de:8*a+20*ρ=8:=by clear * - big enough;grind -ring
   have rem:a≤6∨a=11∨16≤a:=by clear * - ha de;grind -ring
   rcases rem with h|h|h
   ·grind -ring
   ·by_cases hh:H=0
    ·have u:t=6:=by clear * - tt hh h yh yl;grind -ring
     grind -ring
    grind -ring
   grind -ring
  rcases (show 8*a+20*ρ=0∨8*a+20*ρ=4 by clear * - big d;omega) with hz|hz
  ·have ea:=ex (by omega) rfl
   grind -ring
  have pts:a=3∨8≤a:=by clear * - ha hz;grind -ring
  rcases pts with pts|pts <;> grind -ring
 have h0:=yu (by decide)
 have ah:a≤8*a+20*ρ-8*4+H:=by clear * - h0 pol mh d;grind -ring
 have extra:=gain rfl
 have a1:8*a+20*ρ-8*4=0→a=4→H=4→3≤φ:=by
  intro g he hh
  exact (extra he (by omega) hh jl).1
 clear * - ha mh d pl tt h0 ah az a1 pos j f lev69 tr2 exterior
 have u:=f.s lev69
 norm_num
 by_cases nz:8*a+20*ρ-8*4=0
 ·have hs:=pos (by decide) nz
  clear * - hs nz ha mh pl tt h0 ah az a1 u tr2
  have pts:a=4∨9≤a:=by clear * - nz ha;grind -ring
  rcases pts with rfl|pts <;> grind -ring
 have lo:4≤8*a+20*ρ-8*4:=by clear * - d nz;grind -ring
 by_cases high:16≤8*a+20*ρ-8*4
 ·clear * - high tt mh pl h0 ha exterior
  rcases exterior with h|h|h <;> grind -ring
 have mid:4*a≤8*a+20*ρ-8*4+4*H:=by clear * - high exterior h0 ha mh;grind -ring
 rcases (show 8*a+20*ρ-8*4=4∨8*a+20*ρ-8*4=8∨8*a+20*ρ-8*4=12 by clear * - high lo;omega) with hx|hx|hx <;>
  clear * - hx tt mh pl h0 ha az u mid <;> by_cases huge:6≤a <;> omega
theorem cert9b1 {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=1):
 Check65 ⟨437000,800000,-296000,222000,-806000,915000,407000⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> grind -ring
 interval_cases k
 ·have c:=c9b1_0 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b1_1 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b1_2 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b1_3 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b1_4 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1000);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
theorem pay9b1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=1) (infty:A+4*R≤W-4):
 Rate.paid marked70 4300310 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9b1 level lev69)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBeta9bOne69
section ProofsBeta9bTwo69
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c9b2_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 445000*(a%2)≤437100*(8*a+20*ρ-8*τ)+799070*H-295870*a+203530*y-803550*τ+1079570*max 0 (τ-4)+0*φ+9056000:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;grind -ring
   by_cases hτ:τ=0
   · subst τ;grind -ring
   have yp:y=1:=hy.trans (if_pos (by omega))
   have pol0:=s.polar63 (by decide) (by omega)
   norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at pol0
   have ap:a%2=0:=by have:=f.az j.1;grind -ring
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;grind -ring
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;grind -ring
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;grind -ring
 clear * - big ha ht mh hy pol pl;grind -ring
theorem c9b2_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 445000*(a%2)≤437100*(8*a+20*ρ-8*τ)+799070*H-295870*a+203530*y-803550*τ+1079570*(if τ=8 then τ else max 0 (τ-4))+0*φ+4527000+116800*i:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;grind -ring
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;grind -ring
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy;grind -ring
   have hi:8≤τ:=by clear * - hn pay ht dv hpos small;grind -ring
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;grind -ring
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;grind -ring
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
   clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2;grind -ring
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de2;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn pay de2;grind -ring
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;grind -ring
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;grind -ring
   subst a;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;grind -ring
 clear * - hn pay big ha ht mh hy pol pl;grind -ring
theorem c9b2_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 445000*(a%2)≤437100*(8*a+20*ρ-8*τ)+799070*H-295870*a+203530*y-803550*τ+1079570*(if τ=8 then τ else max 0 (τ-4))+0*φ+116800*i:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;grind -ring
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;grind -ring
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;grind -ring
     subst a;have:=pos de3;have:=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - hn pay ht dv hτ0 hτ4;grind -ring
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by grind -ring
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;grind -ring
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;grind -ring
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
   clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2;grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;grind -ring
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;grind -ring
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy;grind -ring
   have az:=f.az j.1
   have hiFee:=shared9blong_fee68 s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by grind -ring
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   · rw[if_pos h8];grind -ring
   have h12:12≤τ:=by grind -ring
   have fee:=hiFee (by omega)
   clear * - hn pay bound h12 ha hy1 fee tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5]
   by_cases zero:τ=0
   · have aa:a≤8:=(pol.resolve_right (by omega)).2.trans de5.le
     subst τ;grind -ring
   have node:=s.double63 (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4≤τ:=by grind -ring
   have ah:a≤H+1:=by grind -ring
   by_cases h4:τ=4
   · have hH:1≤H:=by
       by_contra! he
       have a1:a=1:=by grind -ring
       clear * - hn pay de5 h4 a1
       grind -ring
     grind -ring
   have hi:8≤τ:=by grind -ring
   split_ifs <;> grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=doubleTwelve70 s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;grind -ring
   rw[max_eq_right (by omega)]
   grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6;grind -ring
 have sharp:=s.double63
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c9b2_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 445000*(a%2)≤437100*(8*a+20*ρ-8*τ)+799070*H-295870*a+203530*y-803550*τ+1079570*max 0 (τ-4)+0*φ-4506000:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 · subst τ;grind -ring
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;grind -ring
   grind -ring
 by_cases he8:τ=8
 · subst τ;grind -ring
 have h12:12≤τ:=by grind -ring
 by_cases big:24≤τ
 · have fee:=shared9blong_fee68 s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - fee yp tt d big mh
   grind -ring
 rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;> grind -ring
theorem c9b2_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 445000*(a%2)≤437100*(8*a+20*ρ-8*τ)+799070*H-295870*a+203530*y-803550*τ+1079570*(if τ=8 then τ else max 0 (τ-4))+0*φ:=by
 have jl:1≤l∧l≤2:=by rw[lev69];decide
 have j:=jl;have jl:l≤2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have exclusion (hτ:τ=4) (ha:a=4) (hr:ρ=0) (hh:H=4):False:=
  (s.boost rfl hτ ha hr hh jl).2 lev69
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hi:12≤τ
   · have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have law:=s.law64 (by omega) (by omega)
     have big:12≤τ:=hi
     by_cases e:8≤H
     · clear * - big ah e pl eq ha
       grind -ring
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;omega
     have hh:0≤ρ:=by grind -ring
     have neg:a+y+ρ-2*τ<0:=by grind -ring
     have ht0:0≤t:=by grind -ring
     have cut:a=0→13≤τ:=by intro h0;grind -ring
     have bp:0≤levelBudget64 a ρ τ y t:=by
       unfold levelBudget64
       clear * - ha tt hh eq mh big
       grind -ring
     have bound:2*τ-a-ρ-t-4≤4*φ:=by
       have fee:=law.two lev69
       unfold fee64 root1 at fee
       clear * - big ah e eq ha de3 tt bp fee ht0
       grind -ring
     rw[even]
     rw[ite_eq_right (by omega),max_eq_right (by omega)]
     clear * - big ah cut eq ha de3 tt bound dv law j bp neg even lev69
     by_cases zero:a=0
     ·have hi20:20≤τ:=by grind -ring
      clear * - big ah eq ha de3 tt bound hi20 zero
      grind -ring
     by_cases sml:a=2∧τ=12
     ·have fee:=law.two lev69
      unfold fee64 root1 at fee
      clear * - fee bp sml de3 tt eq ah
      grind -ring
     have split:20≤τ∨τ=16∨τ=12:=by omega
     rcases split with hi|rfl|rfl
     ·clear * - hi ah eq ha de3 tt bound;grind -ring
     ·have p:6≤a:=by grind -ring
      clear * - p ah eq de3 tt bound;grind -ring
     ·have p:7≤a:=by grind -ring
      clear * - p ah eq de3 tt bound;grind -ring
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;grind -ring
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;grind -ring
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;grind -ring
   subst a
   have ff:=shared9blong_fee68 s j (by omega) mh yl yh pl
   by_cases large:12≤τ
   ·have fee:=ff (by omega)
    have y0:=yu (by omega)
    rw[ite_eq_right (by omega),max_eq_right (by omega)]
    clear * - fee tt mh ha large y0 pol az dv
    grind -ring
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;grind -ring
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;grind -ring
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;grind -ring
   have rr:ρ=2*z+1:=by grind -ring
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;grind -ring
   rw [de6] at pol
   have ff:=shared9blong_fee68 s j (by omega) mh yl yh pl
   clear * - ea mh yl yh pl dv yu ht ha pol az tt par ff
   by_cases nullOrder:τ=0
   ·subst τ;grind -ring
   have y0:=yu (by omega);subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8≤τ:=by grind -ring
   have fee:=ff large
   by_cases eight:τ=8
   ·rw[ite_eq_left eight];grind -ring
   rw[ite_eq_right eight,max_eq_right (by omega)]
   have very:12≤τ:=by grind -ring
   have support:a≤12+H:=by grind -ring
   clear * - fee tt mh ha very support ea pl dv
   by_cases far:24≤τ
   ·grind -ring
   rcases (show τ=12∨τ=16∨τ=20 by omega) with rfl|rfl|rfl <;>
    by_cases excess:4≤H <;> try grind -ring
   all_goals have zl:-2≤z:=by grind -ring
   all_goals have zu:z≤4:=by grind -ring
   all_goals interval_cases z <;> grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;grind -ring
 clear * - big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;grind -ring
 have h8:8≤τ:=by grind -ring
 grind -ring
theorem cert9b2 {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=2):
 Check65 ⟨437100,799070,-295870,203530,-803550,1079570,0⟩ marked70 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> grind -ring
 interval_cases k
 ·have c:=c9b2_0 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b2_1 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b2_2 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b2_3 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
 ·have c:=c9b2_4 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤1);simp[marked70,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;grind -ring
theorem pay9b2 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=2) (infty:A+4*R≤W-4):
 Rate.paid marked70 4300310 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9b2 level lev69)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBeta9bTwo69
