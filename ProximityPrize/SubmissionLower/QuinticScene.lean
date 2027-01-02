import ProximityPrize.SubmissionLower.SparseRootLane
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
noncomputable section
namespace ahk.Geo
section
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
section
local instance rrn:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance rro:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem rrP(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (q:fyv fzd (adu fy2 aEO)
   (fyZ (Generic 2) (dIt slots Ω) (auB c V)) 3 r d)
  (p:fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (auB c V)) 4 r e):
  4*ratio e 1-3*ratio d 1=((wt (fsT slots 0) f:ℚ)+1)/3612000:=by
 obtain⟨a,ha,ha',haj,hai,_⟩:=fyv.fyR (n:=1) fyw hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fAC hc hpr hf ht p
 have ht₃:=fzh (E:=fzd) (adu fy2 aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fAD aEO) hb
 have hd:d 0=fzb 3 (adu fy2 aEO):=q.volume
 have he:e 0=fzb 4 (adu fAD aEO):=p.volume
 have hi:fAD (.inl 0)=0:=rfl
 have hl:adu fAD aEO 0=3611999:=rfl
 rw[ha',haj,hai,←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 linarith only[ht₃,ht₄]
end
section
local instance rrp:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem rrN(hc:c≠0)[Module.Finite Ω V]
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 aEO):
  finrank Ω (auB c V)≤277200*(wt (fsT slots 0) f+1) *
   finrank (Generic 2) (fyZ (Generic 2) (dIt slots Ω) (auB c V)):=by
 have h:=fyw.rank MonomialOrder.lex ht.2
 rw[fy6 hc,fy0,
  fy6 ((map_ne_zero_iff _ (fyV slots Ω)).mpr hc)]
 refine h.trans (Nat.mul_le_mul_right _ ?_)
 rw[Fin.prod_univ_two]
 change (wt (fsT slots 0) f+1)*(wt (fsT slots 1) f+1)≤_
 have hs:wt (fsT slots 1) f≤277199:=((ba9 slots).mp (hv hf)).2.2 1
 rw[mul_comm (wt (fsT slots 0) f+1)]
 exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)
theorem rrO
  (hv:U≤ba8 slots Ω 88021 28892 aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((aEO u:ℚ)+1)))
  (q:fyv fzd (adu fy2 aEO)
   (fyZ (Generic 2) (dIt slots Ω) U) 3 r d)
  (p:fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) U) 4 r e):
  r≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 2) (dIt slots Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=rrP (d:=d) (e:=e) (r:=r) hc hpr hf ht
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':=rrN hc hf ht hV
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fyw.fto hv)
 have ht':wt (fsT slots 0) f≤3611999:=((ba9 slots).mp (hV hf)).2.2 0
 have hl:((wt (fsT slots 0) f:ℚ)+1)/3612000≤1:=by
  have:(wt (fsT slots 0) f:ℚ)≤3611999:=by exact_mod_cast ht'
  linarith
 change r≤ min 1 (4*ratio e 1-3*ratio d 1)*ratio d 3
 rw[hw,min_eq_right hl]
 refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 norm_num[Fin.prod_univ_two,aEO] at hh ⊢
 linarith only[hh]
end
end
section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
section
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:aeP (val p.mass)}
local notation "unitC" => baw.avW.factor
theorem fAB.rrq(ss:fAB N G C E p tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:fyv fzd (adu fy2 aEO)
   (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact rrO (ss.box t) hr q u
theorem fAB.rrL(ss:fAB N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fzd (adu fy2 aEO)
    (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:fyv fyS (adu fAD aEO)
    (fyZ (Generic 1) (dIt fAI Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.right.axa i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.rrq hi he he q u⟩
end
section
local instance rrG:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem rrJ(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 aEO)
  (q:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r d)
  (p:fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (auB c V)) 4 r e):
  ((wt (fsT slots 0) f:ℚ)+1)/3612000≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fAC hc hpr hf ht p
 have ht₃:=fzi (E:=fyS) (adu fy3 aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fAD aEO) hb
 have hd:d 0=fzb 4 (adu fy3 aEO):=q.volume
 have he:e 0=fzb 4 (adu fAD aEO):=p.volume
 have hi:fAD (.inl 0)=0:=rfl
 have hl:adu fAD aEO 0=3611999:=rfl
 have hi':fy3 (.inl 0)=1:=rfl
 have hl':adu fy3 aEO 0=277199:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (fsT slots 1) f:ℚ)≤277199:=by
  exact_mod_cast (show wt (fsT slots 1) f≤277199 from ((ba9 slots).mp (hv hf)).2.2 1)
 have h₁:(wt (fsT slots 0) f:ℚ)≤3611999:=by
  exact_mod_cast (show wt (fsT slots 0) f≤3611999 from ((ba9 slots).mp (hv hf)).2.2 0)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])
theorem rrI
  (hv:U≤ba8 slots Ω 88021 28892 aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((aEO u:ℚ)+1)))
  (q:fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r d)
  (p:fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 1) (dIt fza Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=rrJ (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (auB c V)≤(wt (fsT slots 0) f+1) *
   finrank (Generic 1) (fyZ (Generic 1) (dIt fza Ω) (auB c V)):=by
  rw[fy6 hc,fy0,
   fy6 ((map_ne_zero_iff _ (fyV fza Ω)).mpr hc)]
  have hh:=fyx.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fyx.fto hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':adu fy3 aEO 0=277199:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,aEO] at hh ⊢
 linarith only[hh]
end
section
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{p:Parameters}{tab:aeP (val p.mass)}
local notation "unitC" => baw.avW.factor
theorem fAB.rrH(ss:fAB N G C E p tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fyS (adu fy3 aEO)
    (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 (tab.R i) d)
    (u:fyv fyS (adu fAD aEO)
    (fyZ (Generic 1) (dIt fAI Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.left.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.right.axa i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,rrI (ss.box t) hm q u⟩
end
end
end ahk.Geo
end
namespace ahk.aeH
set_option backward.isDefEq.respectTransparency false
open Finset
structure rq7(κ:Type*) (F:aeH) (mode:ℕ) {m:ℚ}
  (L:aeP m){ι:Type*}(I:Finset ι)(weight t N:ι→ℚ)(t₀ s b Q:ℚ):Prop where
 nonneg:∀i∈I,0≤weight i
 time:∀i∈I,0≤t i
 agx:∀i∈I,F.f*weight i≤N i
 axa:∀J⊆I,0<(∑i∈J,weight i)→ ∀i<L.n,0<L.R i →
  ∃(P:j3K (L.R i)) (U:Residual3 (L.R i)),
   (t₀<L.level i→ P.kvr (L.level i-t₀) s b Q) ∧
   Alignment P mode U ∧
   F.kCj κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂
variable{ι κ:Type*}{F:aeH}{mode:ℕ}{m t₀ s b Q:ℚ}
variable{L:aeP m}{I:Finset ι}{weight t N:ι→ℚ}
theorem rq7.source(h:F.rq7 κ mode L I weight t N t₀ s b Q):
  F.Source κ L I weight t N:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro J hJ hp i hi hR
 obtain⟨_,_,_,_,h⟩:=h.axa J hJ hp i hi hR
 exact h.axa
end ahk.aeH
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
variable{Q:aeH}{t₀ b₀:ℚ}
theorem fAB.rrk(ss:fAB N G C E p tab)
  (hp:kEw.kCk N C tab t₀ s b₀ x)
  (h:kEv.kCl N C Q tab U₀ w t count):
  Q.rq7 ℕ 3 tab U₀ w t count t₀ s b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAJ hi hR
 exact⟨u.four,q.three,hp i hi hR j f hj he u,
  .base q.three hc,
  h.axa I hI hpos i hi hR j d hj he q⟩
theorem fAB.rrl(ss:fAB N G C E p tab)
  (hp:kEw.kCk N C tab t₀ s b₀ x)
  (h:kEw.lens.kCl N C Q tab U₀ w t count):
  Q.rq7 ℕ 5 tab U₀ w t count t₀ s b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,hj,he,u⟩:=ss.left.axa i hi hR
 exact⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
  .right u.four (by simpa using u.four.rank₄),
  h.axa I hI hpos i hi hR j d hj he u⟩
theorem fAB.rrm(ss:fAB N G C E p tab)
  (hp:kEw.kCk N C tab t₀ s b₀ x)
  (h:kEI.lens.kCl N C Q tab U₀ w t count):
  Q.rq7 ℕ 5 tab U₀ w t count t₀ s b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAF hi hR
 exact⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
  .right q.four hc,
  h.axa I hI hpos i hi hR j d hj he q⟩
theorem fAB.rrx(ss:fAB N G C E p tab)
  (hp:kEI.kCk N C tab t₀ s b₀ x)
  (h:kEv.kCl N C Q tab U₀ w t count):
  Q.rq7 ℕ 3 tab U₀ w t count t₀ s b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.rrL hi hR
 exact⟨u.four,q.three,hp i hi hR j f hj he u,
  .base q.three hc,
  h.axa I hI hpos i hi hR j d hj he q⟩
theorem fAB.rry(ss:fAB N G C E p tab)
  (hp:kEI.kCk N C tab t₀ s b₀ x)
  (h:kEI.lens.kCl N C Q tab U₀ w t count):
  Q.rq7 ℕ 5 tab U₀ w t count t₀ s b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,hj,he,u⟩:=ss.right.axa i hi hR
 exact⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
  .right u.four (by simpa using u.four.rank₄),
  h.axa I hI hpos i hi hR j d hj he u⟩
theorem fAB.rrz(ss:fAB N G C E p tab)
  (hp:kEI.kCk N C tab t₀ s b₀ x)
  (h:kEw.lens.kCl N C Q tab U₀ w t count):
  Q.rq7 ℕ 5 tab U₀ w t count t₀ s b₀ x:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro I hI hpos i hi hR
 obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.rrH hi hR
 exact⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
  .right q.four hc,
  h.axa I hI hpos i hi hR j d hj he q⟩
/-- Either pane can witness pressure. All three directions of motion use that witness. -/
def rq9(N:Net Ω (Fin 5))(C:ℕ){μ:ℚ}(tab:aeP μ)
  (t₀ s b₀ x:ℚ):Prop:=
 kEw.kCk N C tab t₀ s b₀ x∨kEI.kCk N C tab t₀ s b₀ x
theorem fAB.rrb(ss:fAB N G C E p tab)
  (hp:rq9 N C tab t₀ s b₀ x):
  (kEv.kCl N C Q tab U₀ w t count→Q.rq7 ℕ 3 tab U₀ w t count t₀ s b₀ x) ∧
  (kEw.lens.kCl N C Q tab U₀ w t count→Q.rq7 ℕ 5 tab U₀ w t count t₀ s b₀ x) ∧
  (kEI.lens.kCl N C Q tab U₀ w t count→Q.rq7 ℕ 5 tab U₀ w t count t₀ s b₀ x):=by
 rcases hp with hp|hp
 · exact⟨ss.rrk hp,ss.rrl hp,ss.rrm hp⟩
 exact⟨ss.rrx hp,ss.rrz hp,ss.rry hp⟩
theorem fAB.rru(ss:fAB N G C E p tab)
  (hp:rq9 N C tab t₀ s b₀ x):a6H tab t₀ s b₀ x:=by
 rcases hp with hp|hp
 · exact hp.kCH ss.left
 exact hp.kCH ss.right
end ahk.Geo
end
namespace ahk.Certificate.Tangent
set_option backward.isDefEq.respectTransparency false
def terminal(n S α β g u:ℕ):Prop:=
 if n=2 then α+β≤u∨4*g*β+S*(α-3*β)≤S*u ∨
  4*g*α+S*(3*β-α)≤3*S*u
 else β*S+α*g+(α-4*β)*min (S-g) (S/4)≤S*u
instance (n S α β g u:ℕ):Decidable (terminal n S α β g u):=by
 unfold terminal
 infer_instance
variable{n S α β g u:ℕ}
theorem diff(x y:ℕ):((x-y:ℕ):ℚ)=max 0 ((x:ℚ)-y):=by
 rcases le_total x y with h|h
 · rw[Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
 rw[Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
theorem terminal.sound(hs:0<S)(hs':4∣S)(hg:g≤S)
  (h:terminal n S α β g u):
  (if n=2 then reo (rat S α) (rat S β) (rat S g) else ren (rat S α) (rat S β) (rat S g))≤rat S u:=by
 have hp:(0:ℚ)<S:=by exact_mod_cast hs
 have step (a b:ℕ) (c:ℚ) (hc:0≤c):
   max 0 ((a:ℚ)/S-c*(b/S))=max 0 ((a:ℚ)-c*b)/S:=by
  rw[←mul_div_assoc,←sub_div,←max_div_div_right hp.le,zero_div]
 unfold terminal at h
 unfold rat
 split at h
 · rename_i hn
   rw[if_pos hn,reo]
   rcases h with h|h|h
   · apply min_le_of_left_le
     rw[←add_div,div_le_div_iff_of_pos_right hp]
     exact_mod_cast h
   · apply min_le_of_right_le
     apply min_le_of_left_le
     rw[step _ _ 3 (by norm_num)]
     have hc:4*(g:ℚ)*β+S*((α-3*β:ℕ):ℚ)≤S*(u:ℚ):=by exact_mod_cast h
     rw[diff] at hc
     push_cast at hc
     generalize max 0 ((α:ℚ)-3*β)=term at hc ⊢
     field_simp
     linarith only[hc]
   · apply min_le_of_right_le
     apply min_le_of_right_le
     rw[←mul_div_assoc 3 (β:ℚ) (S:ℚ),←sub_div,show max 0 ((3*(β:ℚ)-α)/S)=max 0 (3*(β:ℚ)-α)/S by
      rw[←max_div_div_right hp.le,zero_div]]
     have hc:4*(g:ℚ)*α+S*((3*β-α:ℕ):ℚ)≤3*S*(u:ℚ):=by exact_mod_cast h
     rw[diff] at hc
     push_cast at hc
     generalize max 0 (3*(β:ℚ)-α)=term at hc ⊢
     field_simp
     linarith only[hc]
 · rename_i hn
   rw[if_neg hn,ren,step _ _ 4 (by norm_num)]
   have he:((S/4:ℕ):ℚ)=(S:ℚ)/4:=by
    apply(eq_div_iff (by norm_num:(4:ℚ)≠0)).mpr
    exact_mod_cast Nat.div_mul_cancel hs'
   have hm:min (1-(g:ℚ)/S) (1/4)=min ((S:ℚ)-g) ((S:ℚ)/4)/S:=by
    rw[←min_div_div_right hp.le,sub_div,div_self hp.ne']
    field_simp
   rw[hm]
   have hc:(β:ℚ)*S+α*g+((α-4*β:ℕ):ℚ)*((min (S-g) (S/4):ℕ):ℚ)≤S*(u:ℚ):=by
    exact_mod_cast h
   rw[diff,Nat.cast_min,Nat.cast_sub hg,he] at hc
   push_cast at hc
   generalize max 0 ((α:ℚ)-4*β)=term at hc ⊢
   field_simp
   linarith only[hc]
variable{N i a T z X₀ U m k:ℕ}
structure Proof(n N i S a T g z X₀ U m k α β u:ℕ):Prop where
 low:0<X₀
 high:0<U
 radius:X₀*U*m^n*N≤ i*S^(n+2)
 scale:0<k
 range:g≤S
 aOD:n*T*(S^2+k^2)*X₀+T*m*S^2≤2*n*k*(α+a)*S*X₀
 agx:T*m*S≤2*n*k*β*U
 cap:terminal n S α β g u
 pay:2*n*k*(a+u)≤(n+2)*T*m+2*n*k*z
def test(n N i S a T g z X₀ U m k α β u:ℕ):=
 decide (0<X₀∧0<U∧X₀*U*m^n*N≤ i*S^(n+2)∧0<k∧g≤S ∧
  n*T*(S^2+k^2)*X₀+T*m*S^2≤2*n*k*(α+a)*S*X₀∧T*m*S≤2*n*k*β*U ∧
  terminal n S α β g u∧2*n*k*(a+u)≤(n+2)*T*m+2*n*k*z)
theorem rrv(h:test n N i S a T g z X₀ U m k α β u=true):
  Proof n N i S a T g z X₀ U m k α β u:=by
 unfold test at h
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩:=of_decide_eq_true h
 exact⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
theorem Proof.sound(h:Proof n N i S a T g z X₀ U m k α β u)
  (hn:n=2∨n=3)(hN:0<N)(hs:0<S)(hd:4∣S):
  Face n (aha N i) (rat S a) (rat S T) (rat S g) (rat S z)
   (rat S X₀) (rat S U) (rat S m) (rat S k) (rat S α) (rat S β):=by
 have hx:(0:ℚ)<X₀:=by exact_mod_cast h.low
 have hu:(0:ℚ)<U:=by exact_mod_cast h.high
 have hk:(0:ℚ)<k:=by exact_mod_cast h.scale
 have hp:(0:ℚ)<S:=by exact_mod_cast hs
 refine⟨hn,by unfold rat;positivity,by unfold rat;positivity,hG6 _ _,?_,
  by unfold rat;positivity,hG6 _ _,hG6 _ _,?_,?_,?_⟩
 · have hr:(X₀:ℚ)*U*(m:ℚ)^n*N≤(i:ℚ)*S^(n+2):=by exact_mod_cast h.radius
   rw[pow_add] at hr
   unfold rat aha
   rw[div_pow]
   field_simp
   linarith only[hr]
 · have ht:(n:ℚ)*T*((S:ℚ)^2+(k:ℚ)^2)*X₀+T*m*(S:ℚ)^2 ≤
     2*(n:ℚ)*k*((α:ℚ)+a)*S*X₀:=by exact_mod_cast h.aOD
   unfold ney rat
   field_simp
   linarith only[ht]
 · have ht:(T:ℚ)*m*S≤2*(n:ℚ)*k*β*U:=by exact_mod_cast h.agx
   unfold rat
   field_simp
   linarith only[ht]
 · have ht:2*(n:ℚ)*k*((a:ℚ)+u)≤(n+2:ℚ)*T*m+2*n*k*(z:ℚ):=by exact_mod_cast h.pay
   have hc:=terminal.sound hs hd h.range h.cap
   refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl)
    (by unfold rat;positivity)) ?_
   unfold rat
   field_simp
   linarith only[ht]
end ahk.Certificate.Tangent
namespace ahk.aeH
set_option backward.isDefEq.respectTransparency false
open Finset ahk.Certificate ahk.Certificate.Tangent
variable{ι κ:Type*}{F:aeH}{mode n:ℕ}{m t₀ s b Q:ℚ}
variable{L:aeP m}{I:Finset ι}{weight t N:ι→ℚ}
section
variable{W a T g ρ z X₀ U m₀ k α β:ℚ}
/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem rq7.stop(h:F.rq7 κ mode L I weight t N t₀ s b Q)
  (rate:kCo F W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  {i:ℕ}(hi:i<L.n)(hR:0<L.R i)(hρ:ρ≤L.R i)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(cap:∀P:j3K (L.R i),
   (t₀<L.level i→ P.kvr (L.level i-t₀) s b Q) →
   z<L.level i-mean J weight t→ P.r₁≤g)
  (f:Face n ρ a T g z X₀ U m₀ k α β):
  L.level i≤ mean J weight t+z:=by
 obtain⟨P,V,hp,hlink,hfix⟩:=h.axa J hJ (rate.weight.trans_le hw) i hi hR
 have hc:=hfix.agu rate (fun j hj=>h.nonneg j (hJ hj)) hw
  (fun j hj=>h.agx j (hJ hj))
 by_contra! hz
 have h₀:=cap P hp (by linarith only[hz])
 suffices L.level i-mean J weight t≤z by linarith only[this,hz]
 subst n
 cases hlink with
 | base V hv=>exact Face.base f hR hρ rate.scale h₀ hv hc
 | left=>exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
 | right V hv=>exact Face.other f hR hρ rate.scale h₀ hg hv hc
end
section
variable{W a T g ρ z X₀ U m₀ k α β v:ℚ}
def rq4(t₀ s b Q ρ v g:ℚ):Prop:=
 ∀{R w:ℚ},ρ<R→v<w→ ∀P:j3K R,
  (t₀<w→ P.kvr (w-t₀) s b Q)→ P.r₁≤g
theorem rrh:rq4 t₀ s b Q ρ v 1:=fun _ _ P _=>P.bound
theorem rq7.width(h:F.rq7 κ mode L I weight t N t₀ s b Q)
  (rate:kCo F W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  (ht:mean J weight t≤z)(hρ:0≤ρ)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(hv:0≤v)(cap:rq4 t₀ s b Q ρ v g)
  (f:Face n ρ a T g (v-z) X₀ U m₀ k α β):
  L.hHt ρ v:=by
 refine⟨hv,?_⟩
 intro i hi hr
 by_contra! hh
 have hc:=h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
  (fun P hp _=>cap hr hh P hp) f
 linarith
def hJL(n:ℕ)(t₀ s b Q ρ a T z v:ℚ):Prop:=
 0≤v∧ ∃g X₀ U m₀ k α β,g≤(1:ℚ)∧rq4 t₀ s b Q ρ v g ∧
  Face n ρ a T g (v-z) X₀ U m₀ k α β
theorem rq7.average(h:F.rq7 κ mode L I weight t N t₀ s b Q)
  (rate:kCo F W a T)(hn:n=if mode=3 then 2 else 3)
  {D:ℕ}(hd:0<D)(x:ℕ→ℚ)
  (paths:∀j<D,L.hHt (aha D j) (x j)∨hJL n t₀ s b Q (aha D j) a T z (x j))
  (budget: ∑j∈range D,x j<(D:ℚ)*m):
  kC4 I weight t W z:=by
 intro J hJ _ hw
 by_contra! hh
 apply not_le_of_gt budget
 apply L.integrate hd
 intro j hj
 rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
 · exact hw'
 exact h.width rate hJ hw hh.le (hKq _ _) hn hg hv hc hf
end
end ahk.aeH
namespace ahk.Certificate.Tangent
set_option backward.isDefEq.respectTransparency false
open ahk.aeH
variable{n N i S a T g t s b v r z Z₀ X₀ U m k α β u p₂ p₃:ℕ}{Q:ℚ}
def rri(N i S t s b v r Z₀ g p₂ p₃:ℕ):Bool:=
 decide (S≤g∨t≤Z₀∧0<v∧kBU N S s b v r (Z₀-t) g p₂ p₃ i)
theorem rri.sound(hn:0<N)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)(hQ:rat r v≤Q)
  (h:rri N i S t s b v r Z₀ g p₂ p₃=true):
  rq4 (rat S t) (rat S s) (rat S b) Q (aha N i) (rat S Z₀) (rat S g):=by
 intro R w hR hw P hP
 have hS₀:0<S:=by omega
 unfold rri at h
 rcases of_decide_eq_true h with hp|⟨ht,hv,hc⟩
 · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀:0<(S:ℚ))).mpr
    (by exact_mod_cast hp))
 have htw:rat S t<w:=((hKl hS₀).mpr ht).trans_lt hw
 exact(kBU.sound hn hS hs hb hr hv hc (hP htw) hQ hR
  (by rw[rat_sub ht];linarith only[hw])).le
def line(n N i S t s b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u:ℕ):=
 decide (z≤Z₀) && rri N i S t s b v r Z₀ g p₂ p₃ &&
  test n N i S a T g (Z₀-z) X₀ U m k α β u
theorem line.sound(hn:n=2∨n=3)(hN:0<N)(hS:S=100000000)
  (hs:0<s)(hb:0<b)(hr:0<r)(hQ:rat r v≤Q)
  (h:line n N i S t s b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u=true):
  hJL n (rat S t) (rat S s) (rat S b) Q (aha N i) (rat S a) (rat S T) (rat S z) (rat S Z₀):=by
 simp only[line,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hc⟩,hf⟩:=h
 have hp:0<S:=by omega
 have f:=rrv hf
 refine⟨hG6 _ _,rat S g,rat S X₀,rat S U,rat S m,rat S k,rat S α,rat S β,
  (div_le_one (show 0<(S:ℚ) by exact_mod_cast hp)).mpr (by exact_mod_cast f.range),
  rri.sound hN hS hs hb hr hQ hc,?_⟩
 rw[←rat_sub hz]
 exact f.sound hn hN hp (by rw[hS];decide)
end ahk.Certificate.Tangent
namespace ahk.aeH
open Finset ahk.Certificate ahk.Certificate.Tangent
variable{ι:Type}{F:aeH}{mode n:ℕ}{m t₀ s δ b Q:ℚ}
variable{L:aeP m}{I:Finset ι}{weight t N:ι→ℚ}
section
variable{W a T g ρ z X₀ U m₀ k α β:ℚ}
/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem qrH.stop(h:F.qrH mode L I weight t N t₀ s δ b Q)
  (rate:kCo F W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  {i:ℕ}(hi:i<L.n)(hR:0<L.R i)(hρ:ρ≤L.R i)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(cap:∀P:j3K (L.R i),
   (t₀<L.level i→ P.j3N (L.level i-t₀) s δ b Q) →
   z<L.level i-mean J weight t→ P.r₁≤g)
  (f:Face n ρ a T g z X₀ U m₀ k α β):
  L.level i≤ mean J weight t+z:=by
 obtain⟨P,V,hp,hlink,hfix⟩:=h.axa J hJ (rate.weight.trans_le hw) i hi hR
 have hc:=hfix.agu rate (fun j hj=>h.nonneg j (hJ hj)) hw
  (fun j hj=>h.agx j (hJ hj))
 by_contra! hz
 have h₀:=cap P hp (by linarith only[hz])
 suffices L.level i-mean J weight t≤z by linarith only[this,hz]
 subst n
 cases hlink with
 | base V hv=>exact Face.base f hR hρ rate.scale h₀ hv hc
 | left=>exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
 | right V hv=>exact Face.other f hR hρ rate.scale h₀ hg hv hc
end
section
variable{W a T g ρ z X₀ U m₀ k α β v:ℚ}
def rq5(t₀ s δ b Q ρ v g:ℚ):Prop:=
 ∀{R w:ℚ},ρ<R→v<w→ ∀P:j3K R,
  (t₀<w→ P.j3N (w-t₀) s δ b Q)→ P.r₁≤g
theorem rrg:rq5 t₀ s δ b Q ρ v 1:=fun _ _ P _=>P.bound
theorem qrH.width(h:F.qrH mode L I weight t N t₀ s δ b Q)
  (rate:kCo F W a T){J:Finset ι}(hJ:J⊆I)(hw:W≤ ∑i∈J,weight i)
  (ht:mean J weight t≤z)(hρ:0≤ρ)
  (hn:n=if mode=3 then 2 else 3)
  (hg:g≤1)(hv:0≤v)(cap:rq5 t₀ s δ b Q ρ v g)
  (f:Face n ρ a T g (v-z) X₀ U m₀ k α β):
  L.hHt ρ v:=by
 refine⟨hv,?_⟩
 intro i hi hr
 by_contra! hh
 have hc:=h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
  (fun P hp _=>cap hr hh P hp) f
 linarith
def rq6(n:ℕ)(t₀ s δ b Q ρ a T z v:ℚ):Prop:=
 0≤v∧ ∃g X₀ U m₀ k α β,g≤(1:ℚ)∧rq5 t₀ s δ b Q ρ v g ∧
  Face n ρ a T g (v-z) X₀ U m₀ k α β
theorem qrH.average(h:F.qrH mode L I weight t N t₀ s δ b Q)
  (rate:kCo F W a T)(hn:n=if mode=3 then 2 else 3)
  {D:ℕ}(hd:0<D)(x:ℕ→ℚ)
  (paths:∀j<D,L.hHt (aha D j) (x j)∨rq6 n t₀ s δ b Q (aha D j) a T z (x j))
  (budget: ∑j∈range D,x j<(D:ℚ)*m):
  kC4 I weight t W z:=by
 intro J hJ _ hw
 by_contra! hh
 apply not_le_of_gt budget
 apply L.integrate hd
 intro j hj
 rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
 · exact hw'
 exact h.width rate hJ hw hh.le (hKq _ _) hn hg hv hc hf
end
end ahk.aeH
namespace ahk.Certificate.Tangent
open ahk.aeH
variable{n N i S a T g t s δ b v r z Z₀ X₀ U m k α β u p₂ p₃:ℕ}{Q:ℚ}
def rrj(n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u:ℕ):=
 decide (z≤Z₀) && rrM N S t s δ b v r Z₀ g p₂ p₃ i &&
  test n N i S a T g (Z₀-z) X₀ U m k α β u
theorem rrj.sound(hn:n=2∨n=3)(hN:0<N)(hS:S=100000000)
  (hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<r)(hQ:rat r v≤Q)
  (h:rrj n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u=true):
  rq6 n (rat S t) (rat S s) (rat S δ) (rat S b) Q (aha N i) (rat S a) (rat S T) (rat S z) (rat S Z₀):=by
 simp only[rrj,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hc⟩,hf⟩:=h
 have hp:0<S:=by omega
 have f:=rrv hf
 refine⟨hG6 _ _,rat S g,rat S X₀,rat S U,rat S m,rat S k,rat S α,rat S β,
  (div_le_one (show 0<(S:ℚ) by exact_mod_cast hp)).mpr (by exact_mod_cast f.range),
  fun hR hw P hP=>rrM.sound hN hS hs hδ hδs hb hr hc hP hQ hR hw,?_⟩
 rw[←rat_sub hz]
 exact f.sound hn hN hp (by rw[hS];decide)
end ahk.Certificate.Tangent
noncomputable section
namespace baw.avW.Mixed
set_option backward.isDefEq.respectTransparency false
open baw.avW
open baw.Lift
open dZX.dZY (dZ1)
open a6C (L a7X)
open dZW (dZ0 dZR d0b)
open dZV (dZZ)
open dRp.adI (specialize mixed)
open Module Finset
open abk.Protocol abk.a5m abk.a5m.Orbit
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}
variable{a h τ C:ℕ}{w:K}{U:Submodule L dZ1}
variable{A₀ B₀:ℕ}
open baw.dZS baw.dZS.dZT dRo.dRq
def principal(S D w P A B h:ℕ):ℤ:=
 36*balance h S 178276 (131071+h) D w w (w/2) 0 0 A B +
  ((A:ℤ)+1)*(B+1)*fui S D w P (131071+h-2*h) (S*178276) 0
theorem dQ3(A₀ B₀:ℕ)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(hlift:dQC g w t h τ C)
  {S D W P:ℕ}(fit:ajh S D W P h)(hsplitC:2*h≤C):
  ∃nh U,dZU D W (altitude S D W nh) A₀ B₀ g w t (2*nh-h) τ C C (principal S D W P A₀ B₀ h) U:=by
 obtain⟨_,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hqsmall,hsplit,hroots⟩:=hlift
 have hshift:131071+(2*nh-h)-2*nh=131071+h-2*h:=by omega
 obtain⟨m₀⟩:=(hsplit 0).agt
 obtain⟨m₁⟩:=(hsplit 1).agt
 let word:I→ L:=fun i=>algebraMap K L (r i)
 have low:=fit.low
 have hi:=(dZ3 S D W hd).trans fit.high
 refine⟨nh,avw Crt word S D W 0 0,low.trans hsplitC,le_rfl,hcap,hi,?_,?_⟩
 · have hk:=fit.stop
   have hp:nh<K1.p:=by change nh<2130706433;omega
   have hr:=dZT.fuf (by omega:0<nh) hp Dpole Crt word S 178276 (131071+(2*nh-h))
    D W 0 0 A₀ B₀ P fit.width fit.dZ6 fit.size
     (by rw[hshift];exact fit.start) (by omega)
   rw[hshift] at hr
   refine le_trans ?_ hr
   unfold principal
   exact add_le_add (mul_le_mul_of_nonneg_left (dZ4 hd hh S 178276 D W A₀ B₀)
    (by decide:(0:ℤ)≤36)) le_rfl
 intro i ih P hP z hz u v m hm
 have hdeg:(a7X (g z)).natDegree≤131071+(2*nh-h):=by
  rw[a7X,Polynomial.natDegree_map]
  exact hdegAll z hz
 have hit:∀j∈marks r (g z),(a7X (g z)).eval (d0b j)=word j:=by
  intro j hj
  have hj':=(Finset.mem_filter.mp hj).2
  dsimp only[a7X,d0b,word]
  rw[Polynomial.eval_map_apply,hj']
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 have hk:=fit.stop
 exact mU5 m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
  hit (hres z hz) hnode h₀ h₁ hsize (by change nh<2130706433;omega)
  (by change 178276+2*q+2<2130706433;omega) hroots (low.trans hsplitC) hcap (ih.trans_le hi)
  (Nat.sub_add_cancel ih.le).le (by rw[mul_add,←add_assoc];exact hm)
end baw.avW.Mixed
end
namespace baw.avW.Mixed.dQE
set_option backward.isDefEq.respectTransparency false
open dRp.dRn dRo.dRr dRo.dRq
open baw.dZS
open K1 (I)
def aaL(x:cfs)(J A B:ℕ)(h:ℤ):=
 x.dQK J A B h+36*B*h*((A:ℤ)+x.D)*x.z
theorem dQ0{x:cfs}(hx:x.dQJ)(J A B h:ℕ)(ha:0<A)(hb:0<B)
  (hh:2*h≤131071+h):
  aaL x J A B h≤Mixed.principal x.S x.D x.W J (A-1) (B-1) h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold aaL cfs.dQK Mixed.principal balance fui ftv fuc
 rw[units,hx.count,hx.degree,hx.index,hx.rank,hc]
 push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
 have hl:=mul_le_mul_of_nonneg_left hx.ajE (show 0≤36*((A:ℤ)+B)*h by positivity)
 linarith only[hl]
/-- The layer weights and the denominator in the pressure table are both normalized by six. -/
def denominator:ℕ:=3120000*276800*92151602049024
structure Panel where
 x:cfs
 J:ℕ
 lo:ℕ
 top:ℕ
 simple:ℕ
 save:ℕ
 mass:ℕ
 slope:ℕ
namespace Panel
def dQ7(p:Panel)(h:ℤ):=
 100000000*aaL p.x p.J 3120000 276800 h -
  (p.mass:ℤ)*denominator*3*(h-p.save)*88024*6
def cost(p:Panel)(h:ℕ):=3*(h-p.save)
def aEh(p:Panel):Prop:=
 p.x.D=88021∧p.x.W=28892 ∧
 970≤p.lo∧p.lo<p.top∧p.top≤5588 ∧
 2*p.J≤p.x.W∧p.x.W+2*p.J≤p.x.D∧2*p.x.S+8*p.J≤p.x.W+2*p.x.D ∧
 p.x.D*(131071+p.lo-2*p.lo)≤p.x.S*178276+p.x.W ∧
 altitude p.x.S p.x.D p.x.W p.top≤6*K1.p ∧
 1000≤p.slope∧1000*(47284+p.lo-2*p.simple)≤p.slope*p.cost p.lo ∧
 p.simple≤p.lo∧3*p.save≤p.lo∧0≤p.dQ7 p.lo∧0≤p.dQ7 p.top
instance (p:Panel):Decidable p.aEh:=by unfold aEh;infer_instance
structure dcu(p:Panel):Prop where
 atj:p.x.dQJ
 data:p.aEh
variable{p:Panel}{h m:ℕ}
theorem fits(ok:p.dcu)(lo:p.lo≤h)(hi:h≤p.top):
  ajh p.x.S p.x.D p.x.W p.J h:=by
 obtain⟨_,_,hl,_,hu,hw,hd,hs,hb,ht,_⟩:=ok.data
 refine⟨by omega,?_,hw,hd,hs,?_,by omega⟩
 · apply le_trans _ ht
   unfold altitude
   gcongr
 exact le_trans (Nat.mul_le_mul_left _ (by omega)) hb
theorem interpolate(p:Panel)(l t h:ℤ):
  (t-l)*p.dQ7 h=(t-h)*p.dQ7 l+(h-l)*p.dQ7 t:=by
 unfold dQ7 aaL cfs.dQK
 ring
theorem nmm(ok:p.dcu)(lo:p.lo≤h)(hi:h≤p.top):
  (p.mass:ℤ)*denominator*p.cost h*88024*6 ≤
   100000000*principal p.x.S p.x.D p.x.W p.J 3119999 276799 h:=by
 obtain⟨_,_,_,h₂,_,_,_,_,_,_,_,_,_,hh,hl,hu⟩:=ok.data
 have h₀:(p.lo:ℤ)≤h:=by exact_mod_cast lo
 have h₁:(h:ℤ)≤p.top:=by exact_mod_cast hi
 have hp:0<(p.top:ℤ)-p.lo:=sub_pos.mpr (by exact_mod_cast h₂)
 have hpr:0≤p.dQ7 h:=by
  apply nonneg_of_mul_nonneg_right _ hp
  rw[interpolate]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hl) (mul_nonneg (sub_nonneg.mpr h₀) hu)
 have he:=dQ0 ok.atj p.J 3120000 276800 h (by decide) (by decide) (fits ok lo hi).stop
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num:(0:ℤ)≤100000000))
 unfold dQ7 at hpr
 unfold cost
 push_cast [Nat.cast_sub (show p.save≤h by omega)]
 linarith only[hpr]
theorem covers(ok:p.dcu)(lo:p.lo≤h)(hm:p.simple≤ m):
  1000*(47284+h-2*m)≤p.slope*p.cost h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,hs,hc,ht,hk,_⟩:=ok.data
 have he:p.cost h=p.cost p.lo+3*(h-p.lo):=by unfold cost;omega
 have hτ:47284+h-2*m≤(47284+p.lo-2*p.simple)+(h-p.lo):=by omega
 rw[he,Nat.mul_add]
 have hw:=Nat.mul_le_mul_right (h-p.lo) hs
 linarith only[Nat.mul_le_mul_left 1000 hτ,hc,hw,Nat.zero_le (h-p.lo)]
end Panel
end baw.avW.Mixed.dQE
noncomputable section
namespace baw.avW.Mixed.dQE
section
set_option backward.isDefEq.respectTransparency false
open baw.baA abk.Geometry dZX.dZY dRo.dRr
open dRp.dRn
open abk.a5m abk.a5m.Orbit K1 a6C Module Finset
variable{h i H:ℕ}{U:Submodule L dZ1}
def rrt(H:ℕ)(U:Submodule L dZ1)(h i:ℕ):ℚ:=
 6*(Mixed.drop 88021 28892 H 3119999 276799 U h i:ℚ)/denominator
theorem rrr(hi:i<H):
  6*Mixed.drop 88021 28892 H 3119999 276799 U h i≤denominator:=by
 let W:=H-(i+1)
 let T:=Amb 88021 28892 3119999 276799 (131071+h)
 have le:Mixed.axa 88021 28892 H 3119999 276799 U h i≤T (W+1):=by
  rw[show W+1=H-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=kgr (E:=L) (M:=dZ1)
  (Mixed.axa 88021 28892 H 3119999 276799 U h i) (T W)
 have li:=aBO (fun a=>le (hf a)) ht
 have eq:Mixed.axa 88021 28892 H 3119999 276799 U h i⊓T W =
   Mixed.axa 88021 28892 H 3119999 276799 U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (Mixed.kd6 (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show Mixed.drop 88021 28892 H 3119999 276799 U h i=n by unfold Mixed.drop;omega]
 have he:fup 88021 28892 28892 (28892/2)=15356474362984:=by
  exact_mod_cast baw.avW.count
 rw[he] at li
 unfold denominator
 omega
variable{p:Panel}{g:a5j}{t:Finset K}{w:K}{τ:ℕ}
namespace Panel
def height(p:Panel)(h:ℕ):=altitude p.x.S 88021 28892 h
def kSb(p:Panel)(g:a5j)(w:K)(t:Finset K)(h τ nh:ℕ)(U:Submodule L dZ1):=
 dZU 88021 28892 (p.height nh) 3119999 276799 g w t (2*nh-h) τ (p.cost h) (p.cost h)
  (principal p.x.S 88021 28892 p.J 3119999 276799 h) U
variable{nh:ℕ}
theorem cfu(ok:p.dcu)(lo:p.lo≤h)(hi:h≤p.top)
  (u:p.kSb g w t h τ nh U):
  p.mass*denominator*(p.cost h*88024) ≤
  100000000*6*finrank L (Mixed.axa 88021 28892 (p.height nh) 3119999 276799 U (2*nh-h) 0):=by
 have he:=nmm ok lo hi
 rw[ok.data.1,ok.data.2.1] at he
 apply Int.ofNat_le.mp
 push_cast
 linarith only[he,u.rank]
def aAM(ok:p.dcu)(lo:p.lo≤h)(hi:h≤p.top)
  (u:p.kSb g w t h τ nh U):ahk.aeP (p.mass/100000000:ℚ) where
 n:=p.height nh
 scale:=(p.cost h*88024:ℕ)
 R:=rrt (p.height nh) U (2*nh-h)
 pos:=by
  exact_mod_cast (show 0<p.cost h*88024 by have:=u.lo;omega)
 lower:=fun i _=>by unfold rrt;positivity
 upper:=by
  intro i hi
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  apply(div_le_iff₀ hd).mpr
  rw[one_mul]
  exact_mod_cast rrr (U:=U) (h:=2*nh-h) hi
 total:=by
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  unfold rrt
  rw[←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum,Mixed.kdt]
  apply(le_div_iff₀ hd).mpr
  have hq:=(Nat.cast_le (α:=ℚ)).mpr (cfu ok lo hi u)
  push_cast at hq ⊢
  linarith only[hq]
end Panel
end
section
set_option backward.isDefEq.respectTransparency false
open abk.Geometry dZX.dZY abk.Protocol abk.a5m abk.a5m.Orbit
open a6C baw.Lift ahk.Geo.ahm.ahl
def rrA:Panel:=⟨qI2,4817,1292,1336,908,0,11912438,15959⟩
theorem rrQ:rrA.dcu:=⟨qIZ,by decide+kernel⟩
def rrE:Panel:=⟨qI2,4817,1248,1336,883,0,11673472,15386⟩
theorem rrF:rrE.dcu:=⟨qIZ,by decide+kernel⟩
def rrB:Panel:=⟨qI2,4817,1248,1336,793,48,12176043,16374⟩
theorem rrR:rrB.dcu:=⟨qIZ,by decide+kernel⟩
def m8P:Panel:=⟨qI2,4817,1145,1336,0,128,12559854,17484⟩
theorem rrS:m8P.dcu:=⟨qIZ,by decide+kernel⟩
def m8Q:Panel:=⟨rrW,4599,1337,1861,0,0,12113000,16095⟩
theorem rrT:m8Q.dcu:=⟨rrV,by decide+kernel⟩
def m8R:Panel:=⟨qI1,4166,1862,5588,0,0,13706000,10751⟩
theorem rrU:m8R.dcu:=⟨qIY,by decide+kernel⟩
variable{r:I→K}{g f:a5j}{t:Finset K}{w:K}{B V:Polynomial K}
variable{h a m:ℕ}{p:Panel}
def Panel.matches(p:Panel)(h m:ℕ):Prop:=
 p.lo≤h∧h≤p.top∧p.simple≤ m∧3*p.save+m≤h
def aav(h m:ℕ):=47284+h-2*m
def ak5(h m:ℕ):=if h≤1336 then
 if 908≤ m then rrA else if 793≤ m then rrB else m8P
 else if h≤1861 then m8Q else m8R
theorem selection(hl:1145≤h)(hu:h≤5588)(hm:m≤h)(clear:1337≤h∨(m<793∧m+384≤h)):
  (ak5 h m).dcu∧(ak5 h m).matches h m:=by
 unfold ak5
 split_ifs
 · exact⟨rrQ,by simp[Panel.matches,rrA];omega⟩
 · exact⟨rrR,by simp[Panel.matches,rrB];omega⟩
 · exact⟨rrS,by simp[Panel.matches,m8P];omega⟩
 · exact⟨rrT,by simp[Panel.matches,m8Q];omega⟩
 · exact⟨rrU,by simp[Panel.matches,m8R];omega⟩
theorem Panel.nXw(ok:p.dcu)(hh:p.matches h m)(hm:m≤h)
  (ch:Chord r g t B V f a w)(agree:∀z∈t,178276≤(marks r (g z)).card)
  (he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g w t h τ C):
  ∃nh U,p.kSb g w t h (aav h m) nh U:=by
 obtain⟨hl,hu,_,hk⟩:=hh
 have fit:=Panel.fits ok hl hu
 have stop:=ok.data.2.2.2.2.1
 rw[ok.data.1,ok.data.2.1] at fit
 have hc:2*h+m≤p.cost h:=by unfold cost;omega
 have he':p.cost h≤aav h m:=by unfold cost aav;omega
 have hx:=lif (p.cost h) (aav h m) hc he' (by unfold aav;omega)
 exact dQ3 3119999 276799 ch agree he hx fit (by omega)
def n8t(g:a5j)(w:K)(t:Finset K)(h m:ℕ):Prop:=
 (1337≤h∨(m<793∧m+384≤h)) ∧
 ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→ baw.Lift.dQC g w t h τ C
theorem rrK(hl:1337≤h)(hu:h≤5588)
  (ch:Chord r g t B V f a w)(agree:∀z∈t,178276≤(marks r (g z)).card)
  (he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h):
  ∃m≤h,(dQA.kDA g w t h m∧n8t g w t h m)∧(ak5 h m).dcu∧(ak5 h m).matches h m ∧
   ∃nh U,(ak5 h m).kSb g w t h (aav h m) nh U:=by
 obtain⟨m,hm,pr,lf⟩:=kDY (by omega) hu ch agree he
 obtain⟨ok,hh⟩:=selection (by omega) hu hm (.inl hl)
 exact⟨m,hm,⟨pr,.inl hl,lf⟩,ok,hh,Panel.nXw ok hh hm ch agree he lf⟩
end
section
set_option backward.isDefEq.respectTransparency false
open baw.baA abk.Geometry MvPolynomial
open dRo.dTh (dVZ bb9)
open dZX.dZY (dZ1)
open a6C (L)
open K1 (K)
open ahk.Geo (kfg slots point Ω fAI fza System R Generic)
open abk.a5m abk.a5m.Orbit
open scoped Classical
variable{h i m nh:ℕ}{U:Submodule L dZ1}{p:Panel}
variable{g:a5j}{t:Finset K}{w z:K}
open Module
section
def aEO:Fin 2→ℕ:= ![3119999,276799]
def weights(p:Panel)(h:ℕ):=f2t (p.cost h*p.slope) (p.cost h*1000)
structure View(p:Panel) (h m nh:ℕ):Prop where
 ok:p.dcu
 place:p.matches h m
 cap:p.height nh≤6*K1.p
namespace View
theorem lzr(s:View p h m nh)(j:Fin 5):
  1000*khz (aav h m) (p.cost h) (p.cost h) j≤weights p h j:=by
 have hc:=Panel.covers s.ok s.place.1 s.place.2.2.1
 rw[mul_comm p.slope] at hc
 fin_cases j<;>simp[weights,khz,f2t,aav]<;>first | exact hc | exact(mul_comm _ _).le
theorem le(s:View p h m nh)(j:Fin 5):p.cost h*1000≤weights p h j:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩:=s.ok.data
 fin_cases j<;>simp[weights,f2t]<;>exact Nat.mul_le_mul_left _ hf
theorem low(s:View p h m nh):6≤p.cost h:=by
 have:=s.place.1
 have:=s.place.2.2.2
 have:=s.ok.data.2.2.1
 unfold Panel.cost
 omega
theorem positive(s:View p h m nh)(j:Fin 5):0<weights p h j:=by
 have:=s.low
 exact lt_of_lt_of_le (by omega) (s.le j)
def net(s:View p h m nh)(g:a5j)(w:K)(t:Finset K):Net Ω (Fin 5):=
 filtration slots aEO (f2w g w t) (1000*p.height nh) s.positive
theorem valid(s:View p h m nh):(s.net g w t).Valid bb9:=by
 intro j
 have hq:p.height nh≤bb9*p.cost h:=by
  have:=s.cap
  rw[mul_comm 6] at this
  exact this.trans (Nat.mul_le_mul_left K1.p s.low)
 refine le_trans ?_ (Nat.mul_le_mul_left bb9 (s.le j))
 change 1000*p.height nh≤_
 rw[mul_comm 1000,mul_assoc bb9 _ 1000 |>.symm]
 exact Nat.mul_le_mul_right 1000 hq
theorem sample(s:View p h m nh)(hz:z∈t):
  (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z)))=0:=
 pt1 slots aEO (f2w g w t) ⟨z,hz,rfl⟩ (1000*p.height nh) s.positive
theorem ptX(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)
  (hi:i<p.height nh):
  Mixed.drop 88021 28892 (p.height nh) 3119999 276799 U (2*nh-h) i ≤
   finrank Ω ((r.net g w t).V (1000*(i+1))):=by
 obtain⟨f,hf,li⟩:=Mixed.kch (U:=U) (D₀:=88021) (W₀:=28892)
  (A₀:=3119999) (B₀:=276799) (h:=2*nh-h) hi
 refine pt2 slots aEO (f2w g w t) MonomialOrder.lex _ (entry ∘ f)
  (kc4 li) (fun j=>Mixed.kc3 (hf j)) ?_
 rintro j _ ⟨z,hz,rfl⟩
 exact⟨kfg g w z,rfl,(dZU.kea s hi (hf j) hz).raise 1000 r.lzr⟩
end View
end
namespace View
section
abbrev full(r:View p h m nh) (g:a5j) (w:K) (t:Finset K) (i:ℕ):=
 sections slots aEO (f2w g w t) (weights p h) (1000*(i+1))
theorem kEJ(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(hi:i<p.height nh):
  rrt (p.height nh) U (2*nh-h) i≤6*(finrank Ω (full r g w t i):ℚ) /
   (92151602049024 * ∏j,((aEO j:ℚ)+1)):=by
 have hx:(92151602049024 * ∏j,((aEO j:ℚ)+1))=(denominator:ℚ):=by
  norm_num[aEO,Fin.prod_univ_two,denominator]
 rw[hx,rrt]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.ptX s hi)) (by norm_num)
theorem five(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(hi:i<p.height nh)
  (hr:0<rrt (p.height nh) U (2*nh-h) i):
  ∃d,fyv slots aEO (full r g w t i) 5 (rrt (p.height nh) U (2*nh-h) i) d:=by
 have hv:=r.kEJ s hi
 refine fyJ MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) ?_ hv
 intro hz
 rw[hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
 exact not_lt_of_ge hv hr
theorem three(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(hi:i<p.height nh)
  (hr:0<rrt (p.height nh) U (2*nh-h) i):
  ∃d,fyv fzd (adu fy2 aEO)
   (fyZ (Generic 2) (dIt slots Ω) (full r g w t i)) 3 (rrt (p.height nh) U (2*nh-h) i) d:=
 fyw.data MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) hr (r.kEJ s hi)
theorem ptQ(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(hi:i<p.height nh)
  (hr:0<rrt (p.height nh) U (2*nh-h) i):
  ∃d,fyv fyS (adu fy3 aEO)
   (fyZ (Generic 1) (dIt fza Ω) (full r g w t i)) 4 (rrt (p.height nh) U (2*nh-h) i) d:=
 fyx.data MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) hr (r.kEJ s hi)
theorem ptR(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(hi:i<p.height nh)
  (hr:0<rrt (p.height nh) U (2*nh-h) i):
  ∃d,fyv fyS (adu fAD aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (full r g w t i)) 4 (rrt (p.height nh) U (2*nh-h) i) d:=
 fAC.data MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) hr (r.kEJ s hi)
end
section
variable{μ:ℚ}{rows:ahk.aeP μ}
structure Pattern(p:Panel) (U:Submodule L dZ1) (h nh:ℕ) {μ:ℚ} (rows:ahk.aeP μ):Prop where
 num:rows.n=p.height nh
 weight:rows.scale=(p.cost h*88024:ℕ)
 rank:rows.R=rrt (p.height nh) U (2*nh-h)
def ptZ(r:View p h m nh)(u:p.kSb g w t h (aav h m) nh U):=
 Panel.aAM r.ok r.place.1 r.place.2.1 u
theorem pattern(r:View p h m nh)(u:p.kSb g w t h (aav h m) nh U):
  Pattern p U h nh (r.ptZ u):=⟨rfl,rfl,rfl⟩
theorem ptP(r:View p h m nh):0<factor (p.cost h*1000):=by
 have hh:0<p.cost h:=by have:=r.low;omega
 unfold factor;positivity
theorem level(r:View p h m nh)(link:Pattern p U h nh rows)(i:ℕ):
  ((1000*(i+1):ℕ):ℚ)/factor (p.cost h*1000)=rows.level i:=by
 rw[ahk.aeP.level,link.weight,factor]
 have hh:0<p.cost h:=by have:=r.low;omega
 push_cast
 field_simp
<;>ring
theorem box(r:View p h m nh) (g w t j):
  (r.net g w t).V j≤ba8 slots Ω 88021 28892 aEO:=nl1 _ _ _ _ _
variable{τ κ F:Type} [Fintype τ][Fintype κ][Field F][Algebra Ω F]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{lim:κ→ℕ}{n:ℕ}
variable{π:R →ₐ[Ω] MvPolynomial τ F}
theorem focus(r:View p h m nh)(link:Pattern p U h nh rows)
  (hc:∀j,fyZ F π ((r.net g w t).V j)≤ba8 E F 88021 28892 lim)
  (hd:∀i<p.height nh,0<rrt (p.height nh) U (2*nh-h) i →
   ∃d,fyv E lim (fyZ F π (full r g w t i)) n (rrt (p.height nh) U (2*nh-h) i) d):
  Focus (r.net g w t) π E lim (factor (p.cost h*1000)) n rows:=by
 refine⟨⟨r.ptP,fun j _=>fyB E (hc j) (by decide) (by decide) (fun _=>le_rfl)⟩,?_⟩
 intro i hi hr
 rw[link.num] at hi
 rw[link.rank] at hr ⊢
 obtain⟨d,hd'⟩:=hd _ hi hr
 exact⟨1000*(i+1),d,Nat.mul_le_mul_left 1000 hi,r.level link i,hd'⟩
theorem ptN(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(link:Pattern p U h nh rows):
  Focus (r.net g w t) (dIt fza Ω) fyS (adu fy3 aEO) (factor (p.cost h*1000)) 4 rows:=
 r.focus link (fun j=>fyx.fto (r.box g w t j)) (fun _ hi=>r.ptQ s hi)
theorem ptO(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(link:Pattern p U h nh rows):
  Focus (r.net g w t) (dIt fAI Ω) fyS (adu fAD aEO) (factor (p.cost h*1000)) 4 rows:=
 r.focus link (fun j=>fAC.fto (r.box g w t j)) (fun _ hi=>r.ptR s hi)
theorem ptM(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(link:Pattern p U h nh rows):
  Focus (r.net g w t) (dIt slots Ω) fzd (adu fy2 aEO) (factor (p.cost h*1000)) 3 rows:=
 r.focus link (fun j=>fyw.fto (r.box g w t j)) (fun _ hi=>r.three s hi)
theorem ptL(r:View p h m nh)(s:p.kSb g w t h (aav h m) nh U)(link:Pattern p U h nh rows):
  Focus (r.net g w t) (AlgHom.id Ω R) slots aEO (factor (p.cost h*1000)) 5 rows:=
 r.focus link (fun j=>by rw[pt0];exact r.box g w t j) (fun _ hi=>by rw[pt0];exact r.five s hi)
end
end View
end
section
set_option backward.isDefEq.respectTransparency false
open baw.baA abk.Geometry
open dZX.dZY (dZ1)
open a6C (L)
open K1 (K)
open ahk ahk.Geo ahk.Certificate.a9e
open abk.a5m abk.a5m.Orbit
open scoped Classical
variable{h i m nh:ℕ}{U:Submodule L dZ1}{p:Panel}
variable{g:a5j}{t:Finset K}{w z:K}
open Module
namespace View
theorem m2I(r:View p h m nh) (g w t):bbV (r.net g w t) (p.cost h*p.slope) (p.cost h*1000):=by
 refine⟨r.valid,?_,r.le,?_,rfl,rfl⟩
 · intro i
   change weights p h i≤_
   obtain⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩:=r.ok.data
   fin_cases i<;>simp[weights,f2t]<;>exact Nat.mul_le_mul_left _ hf
 · intro i;fin_cases i<;>rfl
theorem read(r:View p h m nh)(u:p.kSb g w t h (aav h m) nh U):
  baH (r.net g w t) (p.cost h*p.slope) (p.cost h*1000)
   (p.slope/1000) (M:=p.mass) (r.ptZ u):=by
 have hh:0<p.cost h:=by have:=r.low;omega
 obtain⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩:=r.ok.data
 have ha:0<p.slope:=by omega
 refine⟨r.m2I g w t,⟨by positivity,by positivity,?_⟩,r.box g w t,
  r.ptL u (r.pattern u),r.ptM u (r.pattern u),
  r.ptN u (r.pattern u),r.ptO u (r.pattern u),?_⟩
 · push_cast;field_simp
 intro i hi
 exact⟨1000*(i+1),r.level (r.pattern u) i,r.kEJ u hi⟩
theorem ajs(r:View p h m nh)(u:p.kSb g w t h (aav h m) nh U):
  aKn (r.net g w t) (h-p.save) 1000 (M:=p.mass) (r.ptZ u):=by
 have hh:=r.low
 unfold Panel.cost at hh
 refine⟨by omega,by decide,rfl,r.box g w t,fun i hi=>Nat.mul_le_mul_left 1000 hi,?_⟩
 intro i hi
 exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr (r.ptX u hi)) (by norm_num)) (Nat.cast_nonneg _)
def rra(g:a5j)(w:K)(t:Finset K)(h:ℕ)(p:Panel)(f k:ℕ):=
 ∃(N:Net Ω (Fin 5)) (rows:aeP (Dual.val p.mass)) (i j:Bin),
  idp N (p.cost h*p.slope) (p.cost h*1000) (p.slope/1000:ℚ) rows f (f8Q.aQ9 k) i j ∧
  (f8Q.nU6 p.mass p.slope i j).safe (f8Q.agx k i) ∧
  ∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0
theorem pLS(r:View rrB h m nh)(u:rrB.kSb g w t h (aav h m) nh U):
  rra g w t h rrB 6292167 1:=by
 have hx:=r.read u
 obtain⟨i,j,hl,hb⟩:=rrc (r.ajs u) (G:=(rrB.cost h*rrB.slope))
  (by change 3*(h-48)*16374≤1000*(52*(h-48));omega)
  hx.weights hx.left hx.right
 exact⟨_,_,i,j,⟨hx,hl,hb⟩,
  f8Q.dLS.safe f8Q.f9w hl.row hl.aTj hl.aih,fun _ hz=>r.sample hz⟩
theorem pMT(r:View m8P h m nh)(u:m8P.kSb g w t h (aav h m) nh U):
  rra g w t h m8P 6413170 2:=by
 have hx:=r.read u
 obtain⟨i,j,hl,hb⟩:=rrd (r.ajs u) (G:=(m8P.cost h*m8P.slope))
  (by change 3*(h-128)*17484≤1000*(53*(h-128));omega)
  hx.weights hx.left hx.right
 exact⟨_,_,i,j,⟨hx,hl,hb⟩,
  f8Q.dLS.safe f8Q.f9x hl.row hl.aTj hl.aih,fun _ hz=>r.sample hz⟩
theorem pNW(r:View m8Q h m nh)(u:m8Q.kSb g w t h (aav h m) nh U):
  rra g w t h m8Q 6199157 3:=by
 have hx:=r.read u
 obtain⟨i,j,hl,hb⟩:=rre (r.ajs u) (G:=(m8Q.cost h*m8Q.slope))
  (by change 3*(h-0)*16095≤1000*(49*(h-0));omega)
  hx.weights hx.left hx.right
 exact⟨_,_,i,j,⟨hx,hl,hb⟩,
  f8Q.dLS.safe f8Q.f9y hl.row hl.aTj hl.aih,fun _ hz=>r.sample hz⟩
theorem pOY(r:View m8R h m nh)(u:m8R.kSb g w t h (aav h m) nh U):
  rra g w t h m8R 6199157 4:=by
 have hx:=r.read u
 obtain⟨i,j,hl,hb⟩:=rrf (r.ajs u) (G:=(m8R.cost h*m8R.slope))
  (by change 3*(h-0)*10751≤1000*(34*(h-0));omega)
  hx.weights hx.left hx.right
 exact⟨_,_,i,j,⟨hx,hl,hb⟩,
  f8Q.dLS.safe f8Q.f9z hl.row hl.aTj hl.aih,fun _ hz=>r.sample hz⟩
end View
open View
def rq8(g:a5j)(w:K)(t:Finset K)(h m:ℕ):=
 if h≤1336 then
  if 908≤ m then rra g w t h rrA 6199157 0 else
  if 793≤ m then rra g w t h rrB 6292167 1 else
  rra g w t h m8P 6413170 2
 else if h≤1861 then rra g w t h m8Q 6199157 3 else
  rra g w t h m8R 6199157 4
open ahk.Geo.ahm.ahl
variable{r:abk.Protocol.I→K1.K}{f:a5j}{B V:Polynomial K1.K}{a:ℕ}
/-- One lift determines both the divisor prices and the pressure window. -/
theorem rrD(hl:1145≤h)(hu:h≤5588)
  (ch:Chord r g t B V f a w)(agree:∀z∈t,178276≤(marks r (g z)).card)
  (he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(hm:m≤h)
  (lift:n8t g w t h m):rq8 g w t h m:=by
 obtain⟨ok,hh⟩:=selection hl hu hm lift.1
 obtain⟨nh,U,u⟩:=Panel.nXw ok hh hm ch agree he lift.2
 have v:View (ak5 h m) h m nh:=⟨ok,hh,dZU.hi u⟩
 clear ok hh
 unfold rq8
 unfold ak5 at v u
 split_ifs at v u ⊢
 · have:=lift.1;omega
 · exact v.pLS u
 · exact v.pMT u
 · exact v.pNW u
 · exact v.pOY u
theorem rrC(hl:1337≤h)(hu:h≤5588)
  (ch:Chord r g t B V f a w)(agree:∀z∈t,178276≤(marks r (g z)).card)
  (he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h):
  ∃m≤h,(dQA.kDA g w t h m∧n8t g w t h m)∧rq8 g w t h m:=by
 obtain⟨m,hm,pr,ok,hh,nh,U,u⟩:=rrK hl hu ch agree he
 refine⟨m,hm,pr,?_⟩
 have v:View (ak5 h m) h m nh:=⟨ok,hh,dZU.hi u⟩
 clear ok hh
 unfold rq8
 unfold ak5 at v u
 split_ifs at v u ⊢
 · omega
 · exact v.pLS u
 · exact v.pMT u
 · exact v.pNW u
 · exact v.pOY u
end
section
set_option backward.isDefEq.respectTransparency false
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
def band(h m:ℕ):=if h≤1336 then
  if 908≤ m then 0 else if 793≤ m then 1 else 2
 else if h≤1861 then 3 else 4
def advance(k:ℕ):=if k=1 then 6292167 else if k=2 then 6413170 else 6199157
variable{g f:a5j}{w:K}{t:Finset K}{r:I→K}
variable{B V:Polynomial K}{a h m:ℕ}
theorem rrw(d:rq8 g w t h m):
  band h m≤4∧View.rra g w t h (ak5 h m) (advance (band h m)) (band h m):=by
 unfold band ak5
 unfold rq8 at d
 split_ifs at d ⊢<;>exact⟨by decide,d⟩
/-- Geometric information used in forming a list of components. All the pricing and
    motion assertions here refer to a single chord and a single selected window. -/
structure aeS(g:a5j) (w:K) (t:Finset K) (h m:ℕ)
  (N:Net Ω (Fin 5))(rows:aeP (Dual.val (ak5 h m).mass))(i j:Bin):Prop where
 data:∃(r:I→K) (B V:Polynomial K) (f:a5j) (a:ℕ),
  Chord r g t B V f a w∧(∀z∈t,178276≤(marks r (g z)).card)∧(a+891≤B.natDegree∧(1145≤B.natDegree+a∨a+1097≤B.natDegree))∧h≤B.natDegree+a∧B.natDegree≤a+h
 count:264940000000000000=t.card
 low:1145≤h
 high:h≤5588
 simple:m≤h
 five:dQA.kDA g w t h m∧n8t g w t h m
 sel:idp N ((ak5 h m).cost h*(ak5 h m).slope) ((ak5 h m).cost h*1000)
  ((ak5 h m).slope/1000) rows (advance (band h m)) (f8Q.aQ9 (band h m)) i j
 akt:∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0
def nLi:Prop:=
 ∀{g w t h m N rows i j},aeS g w t h m N rows i j →
  Nonempty (dRW N ((ak5 h m).cost h*1000) (ak5 h m).mass (ak5 h m).slope (band h m)
   ((ak5 h m).slope/1000) i j t.card)
theorem rrs(hcol:nLi)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (lo:a+1337≤B.natDegree)(hi:B.natDegree≤a+5588):False:=by
 let h:=B.natDegree-a
 have hl:1337≤h:=by unfold h;omega
 have hu:h≤5588:=by unfold h;omega
 have he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h:=by unfold h;omega
 obtain⟨m,hm,pr,hd⟩:=rrC hl hu c agree he
 obtain⟨hk,N,L,i,j,hw,hf,hz⟩:=rrw hd
 have aCF:aeS g w t h m N L i j:=
  ⟨⟨r,B,V,f,a,c,agree,⟨⟨he.1.1,Or.inl he.1.2⟩,he.2⟩⟩,hn,by omega,hu,hm,pr,hw,hz⟩
 obtain⟨d4M⟩:=hcol aCF
 exact(d4M.bound hk hw hf).not_ge hn.le
end
end baw.avW.Mixed.dQE
end
