import ProximityPrize.SubmissionLower.UpperBid20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{l₀:hGk}{j₁:Bin}
open MvPolynomial (pderiv)
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U:System}
def vbc : System := «Y» * S^4000000 * T^bpB.b
theorem vcF:amg vbc:=
 (hDM.mul (geD.pow _)).mul (hGD.pow _)
theorem vbb : vbc = «Y» * S^4000000 * T^bpB.b := rfl
theorem vcG : vbc = «Y» * T^bpB.b * S^4000000 := by
 exact mul_right_comm ..
def va7(U:System)(P:Ideal R)(d:ℕ):=
 mixed P (U::List.replicate d vbc)/88024^d
theorem vcC(hu:amg U)(hd:dim P=d+1):0≤va7 U P d:=
 div_nonneg (gdM ((hEW.replicate vcF _).cons hu) (by simp[hd]))
  (by positivity)
namespace vcB
variable(l₀)
variable{s r₁:ℚ}{n:ℕ}
theorem rY7(q:bbV N G C)(hp:P.IsPrime)(hi:independent l₀.e P)
  (hd:dim P=2)(h:psy P):Nonempty (pud N l₀.π (l₀.image P) 4 (C*G^2)):=by
 letI:=(l₀.prime hp hi).comap l₀.π
 obtain⟨f,hf,hg⟩:=h
 obtain⟨i,hi',hw⟩:∃i,pderiv i f∉P∧N.w i=C:=by
  rcases hg with ht|ht
  · exact⟨3,ht,q.first⟩
  · exact⟨4,ht,q.second⟩
 have he:(univ.erase i).card=4:=by simp
 have hc:=l₀.center hp hi
 refine pwD (u:=univ.erase i) l₀.direct (l₀.prime hp hi) q.valid ?_
  (fun j _=>q.high j) (by rw[he,hc,hd];decide) (r:=1) (by rw[hc];exact l₀.dimension hp hi) rfl ?_
 · apply rYR (f:=f) N.bound
   · rwa[bb6,hc]
   · rwa[bb6,hc]
 erw [rYQ N.w (mem_univ i)]
 rw[he,hc,hd,hw,show pwF N.w univ=1 by simp[pwF],one_mul]
theorem rY6{M₁:Ideal (MvPolynomial (Fin 4) (Generic 1))}
  (hp:P.IsPrime)(hi:independent l₀.e P)(hd:dim P=2)
  (ht:hHr N C P 1 z s b r₁)(a:ℚ)
  (hm:M₁.IsPrime)(h:M₁<l₀.image P)(hu:dim M₁<4):
  kCu a z s r₁ (dim M₁)≤height N l₀.π (unitC C) M₁:=by
 have hl:=l₀.rY2 hp hi h
 have hh:=hHz (hm.comap l₀.π) hl hp.ne_top
 rw[hd,l₀.shift hm] at hh
 have h₀:2≤dim M₁:=by omega
 interval_cases he:dim M₁
 · exact ht.2.2.1 _ (hm.comap _) hl (by rw[l₀.shift hm,he])
 exact ht.2.1 _ (hm.comap _) hl (by rw[l₀.shift hm,he])
theorem hMm(hp:P.IsPrime)(hi:independent l₀.e P)(hd:dim P=2)
  (hw : vbc = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
  deg (l₀.image P) l₀.D=88024*va7 l₀.u P 1:=by
 have he:=l₀.dimension hp hi
 rw[hd] at he
 have hj:dim (l₀.image P)=1:=Nat.succ.inj he
 have hf:=hDM.mul (l₀.gv.pow l₀.m)
 have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [hEW] using hf) hd.le
 rw[deg,hj,hGk.D,l₀.frame,va7,List.replicate_one,List.replicate_one,hw]
 rw[ptn (hDS l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
  pto (L:=[l₀.u]) (by simpa[hEW] using l₀.gu) hd.le hf l₀.gu,
  hs,ptn (hDS hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
 unfold hGk.image
 ring
end vcB
def vbK(l:hGk)(E:ℚ)(P:Ideal R):=va7 l.u P 1/(4*l.β*Dual.V*E^2)
def vbL(l:hGk)(E:ℚ)(P:Ideal R):=(median-hHU)*vbK l E P
structure vbH(N:Net Ω (Fin 5)) (C:ℕ) (j₁:Bin) (l:hGk) (P:Ideal R):Prop where
 pick:puc N C (nUZ j₁) P
 size:dim P=2
 asH:psy P
 free:independent l.e P
 edge:deg (l.image P) l.D=88024*va7 l.u P 1
theorem vcD(h:puc N C (nUZ j₁) P)(hd:dim P=2)(hs:gdy P 3)
  (hh:psy P):vbH N C j₁ hEb P:=by
 have hi:independent hEb.e P:=rSQ h.prime hs
 exact⟨h,hd,hh,hi,vcB.hMm hEb h.prime hi hd (n:=4000000) vcG (rY0 h.prime hd hs)⟩
theorem vcE(h:puc N C (nUZ j₁) P)(hd:dim P=2)(hs:gdy P 4)
  (hh:psy P):vbH N C j₁ hFU P:=by
 have hi:independent hFU.e P:=rY1 h.prime hs
 exact⟨h,hd,hh,hi,vcB.hMm hFU h.prime hi hd (n:=bpB.b) vbb (rYY h.prime hd hs)⟩
namespace vbH
variable(q₀:vbH N C j₁ l₀ P)
include q₀
theorem rYZ(he:0<E):0≤vbK l₀ E P:=by
 have:=l₀.β_pos
 have:=Dual.hHe
 unfold vbK
 exact div_nonneg (vcC (P:=P) (d:=1) l₀.gu q₀.size) (by positivity)
theorem rY3(he:0<E):0≤vbL l₀ E P:=
 mul_nonneg (sub_nonneg.mpr pui.le) (q₀.rYZ he)
theorem a5c(hs:kCp G C E):
  vbK l₀ E P*(l₀.W:ℚ)/unitC C^(4-1)*(↑(C*G^2:ℕ):ℚ) =
   deg (l₀.image P) l₀.D:=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have he:=hs.aaS
 have hb:=l₀.β_pos
 have hv:=Dual.hHe
 rw[q₀.edge,l₀.rRR,vbK,baw.avW.factor]
 push_cast
 rw[hs.ratio]
 field_simp
theorem site(q:bbV N G C)(hs:kCp G C E)(a:ℚ):
  boa N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (kCr hHU (value 170000) 1)
   (vbK l₀ E P) 1 (kCu a hHU (value j₁.gap) (median-hHU)):=by
 have ht:=q₀.pick.d5e (by rw[q₀.size];decide) q₀.size.le (q₀.pick.over 3 (by decide))
 rw[nX8,q₀.size,show 2-1=1 from rfl] at ht
 have hp:=q₀.pick.prime
 exact⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.rYZ hs.aaS,
  ⟨_,vcB.rY7 l₀ q hp q₀.free q₀.size q₀.asH,(q₀.a5c hs).le⟩,
  (l₀.rRW hp q₀.free).le.trans ht.1,fun _=>vcB.rY6 l₀ hp q₀.free q₀.size ht a⟩
end vbH
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{ls:List Bin}{limit:ℕ}
variable{i j:Bin}{k f:ℕ}{p₁:hGk}{L:aeP (value M)}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem vbI(s:hD7 N G C E L f ls i j)
  (hp:p₁=hEb∨p₁=hFU)
  (hF:Focus N p₁.π fyS (adu p₁.o baw.avW.baD.hHK) (unitC C) 4 L)
  (I₀:Finset (Ideal R))(u ℓ:Ideal R→ℚ)
  (hn:∀a∈I₀,puc N C (nUZ j) a∧independent p₁.e a∧nX8 a≤1)
  (hq:∀a∈I₀, ∀t:ℚ,boa N p₁.π p₁.D (unitC C) p₁.W 4 (p₁.image a)
   (kCr hHU (value 170000) (nX8 a)) (u a) (nX8 a) (kCu t hHU (value j.gap) (ℓ a)))
  (hh:∀a∈I₀,0≤ℓ a∧ℓ a≤value (i.stop-215000)):
  (∑a∈I₀,share (value 170000) (nX8 a) (ℓ a) (u a))<rat 200 i.hi:=by
 obtain⟨hg,hc,h₁,h₂⟩:=hFO s.hFQ.valid'
 have hmon:value (i.stop-215000)≤value (j.stop-215000):=
  Dual.val_le.mpr (Nat.sub_le_sub_right s.hFQ.stop _)
 have hw:p₁.rSA N C L hHU (value j.gap) (value (j.stop-215000)) (value 170000)
   (∑a∈I₀,share (value 170000) (nX8 a) (ℓ a) (u a)):=by
  let pay:p₁.rSz N C hHU (value j.gap) (value (j.stop-215000)) (value 170000):=
   ⟨Ideal R,I₀,id,nX8,u,ℓ,hF.hE4,hg,hc,(h₁.trans h₂),(Dual.gcn _),
    (fun a ha b hb h=>(hn a ha).1.antichain (hn b hb).1
     (p₁.compare (hn a ha).1.prime (hn a ha).2.1 (hn b hb).1.prime (hn b hb).2.1 h)),
    hq,fun a ha=>(hn a ha).2.2,fun a ha=>(hh a ha).1,fun a ha=>(hh a ha).2.trans hmon⟩
  exact hGk.rSz.a9j p₁ pay
 by_contra! hu
 apply s.hFQ.upper
 have hw':=hw.weaken hg hc hu
 rcases hp with rfl|rfl
 · exact Or.inl hw'
 exact Or.inr hw'
theorem vbM(s:hD7 N G C E L f ls i j)
  (ht:median<value i.stop)(hp:p₁=hEb∨p₁=hFU)
  (hF:Focus N p₁.π fyS (adu p₁.o baw.avW.baD.hHK) (unitC C) 4 L)
  (hs:∀a∈A₀,vbH N C j p₁ a):
  (∑a∈A₀,vbL p₁ E a)<rat 200 i.hi:=by
 have he (a) (ha:a∈A₀):nX8 a=1:=by rw[nX8,(hs a ha).size]
 have hc:=vbI s hp hF A₀ (vbK p₁ E) (fun _=>median-hHU)
  (fun a ha=>⟨(hs a ha).pick,(hs a ha).free,(he a ha).le⟩)
  (fun a ha t=>by rw[he a ha];exact(hs a ha).site s.hFy.weights s.hFy.scale t)
  (fun _ _=>⟨sub_nonneg.mpr pui.le,rSH ht⟩)
 apply lt_of_eq_of_lt _ hc
 apply sum_congr rfl
 intro a ha
 rw[he a ha]
 rfl
theorem vbN(s:hD7 N G C E L f ls i j)
  (ht:median<value i.stop)(hp:p₁=hEb∨p₁=hFU)
  (hF:Focus N p₁.π fyS (adu p₁.o baw.avW.baD.hHK) (unitC C) 4 L)
  (hs:∀a∈A₀,vbH N C j p₁ a):
  (∑a∈A₀,va7 p₁.u a 1)≤rat 200 i.hi*(4*p₁.β*Dual.V*E^2)/(median-hHU):=by
 have hh:=(vbM s ht hp hF hs).le
 simp only[vbL,vbK,←mul_sum,←sum_div,←mul_div_assoc] at hh
 have hu:=(div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) p₁.β_pos) Dual.hHe)
  (pow_pos s.hFy.scale.aaS _))).mp hh
 rw[mul_comm] at hu
 exact(le_div_iff₀ (sub_pos.mpr pui)).mpr hu
theorem Regular.vbJ(reg:Regular N C i j g w₀ Γ Δ cut)(s:hD7 N G C E L f ls i j)
  (hs:∀a∈A₀,vbH N C j hEb a)(hn:∀a∈A₀, ¬ hEX a):
  reg.children.hGF hEb E+(∑a∈A₀,vbL hEb E a)<rat 200 i.hi:=by
 let J₀:=hGd Δ cut
 let R₀:=J₀ ∪ A₀
 let ℓ (a:Ideal R):=if a∈A₀ then median-hHU else reg.children.hEc a
 let y (a:Ideal R):=if a∈A₀ then vbK hEb E a else hEb.cost E a (nX8 a)
 have he (a) (ha:a∈A₀):nX8 a=1:=by rw[nX8,(hs a ha).size]
 have hdis:Disjoint J₀ A₀:=by
  apply Finset.disjoint_left.mpr
  intro a ha hx
  have h:=(reg.kid ha).2.2.2
  rw[he a hx] at h
  exact hn a hx ((h.resolve_left (by omega)).2)
 have hq (a) (ha:a∈R₀):puc N C (nUZ j) a∧independent hEb.e a∧nX8 a≤1:=by
  rcases mem_union.mp ha with h|h
  · have hh:=(reg.kid h).2.2.2
    exact⟨(reg.kid h).1,hEb.rSB hh,hh.small⟩
  exact⟨(hs a h).pick,(hs a h).free,(he a h).le⟩
 have hℓ (a) (ha:a∈R₀):0≤ℓ a∧ℓ a≤value (i.stop-215000):=by
  unfold ℓ
  split<;>rename_i h
  · exact⟨sub_nonneg.mpr pui.le,rSH reg.time⟩
  have ht:=(mem_union.mp ha).resolve_right h
  exact⟨reg.children.nonneg a ht,reg.children.stop a ht⟩
 have hh:=vbI s (p₁:=hEb) (Or.inl rfl) s.hFy.left R₀ y ℓ hq (by
  intro a ha t
  by_cases h:a∈A₀
  · simp only[ℓ,y,if_pos h,he a h]
    exact(hs a h).site s.hFy.weights s.hFy.scale t
  simp only[ℓ,y,if_neg h]
  have ht:=(mem_union.mp ha).resolve_right h
  exact hEb.kCL s.hFy.weights s.hFy.scale (reg.kid ht).2.2.2
   (reg.children.d5e a ht) t) hℓ
 apply lt_of_eq_of_lt _ hh
 rw[show R₀=J₀ ∪ A₀ from rfl,sum_union hdis]
 congr 1
 · unfold a9c.Children.hGF
   apply sum_congr (show reg.children.nodes=J₀ from rfl)
   intro a ha
   have hn:=Finset.disjoint_left.mp hdis ha
   simp only[ℓ,y,if_neg hn]
   rfl
 apply sum_congr rfl
 intro a ha
 simp only[ℓ,y,if_pos ha,he a ha]
 rfl
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{ls:List Bin}{limit:ℕ}
variable{i j:Bin}{k f h e:ℕ}{L:aeP (value M)}{I₀:Finset (Ideal R)}{box:Ideal R→Finset K}
namespace sjY
variable(q₀:sjY N C j I₀)
include q₀
theorem vc4(h:J∈f0B I₀):vbH N C j hEb J:=by
 obtain⟨h,hs,hv,ht⟩:=mem_filter.mp h
 exact vcD (q₀.pick J h) (q₀.psC J h) hs ht
theorem t5c(h:J∈f0B I₀):vbH N C j hFU J:=by
 obtain⟨h,hs,hv,ht⟩:=mem_filter.mp h
 exact vcE (q₀.pick J h) (q₀.psC J h) hv ht
end sjY
def pq2(Γ:Finset K)(cut:K→Ideal R)(E:ℚ):=
 ∑a∈f0B ((rYl Γ cut).image cut),vbL hEb E a
theorem Regular.vcR(reg:Regular N C i j g w₀ Γ Δ cut)
  (s:hD7 N G C E L f ls i j):
  0≤pq2 Γ cut E∧reg.children.hGF hEb E+pq2 Γ cut E<rat 200 i.hi:=by
 have h:=reg.toAssignment.qs0
 exact⟨sum_nonneg (fun _ hx=>(h.vc4 hx).rY3 s.hFy.scale.aaS),
  reg.vbJ s (fun _ hx=>h.vc4 hx) (fun a hx=>h.non a (mem_filter.mp hx).1)⟩
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{k n:ℕ}{i₀:Fin 5}
abbrev ptF:=fy4 slots Ω baw.avW.baD.hHK
theorem ptF.eq:ptF=vbc:=by
 rw[vbb,←pw2]
 change ba8 slots Ω 88024 28896 _=_
 congr 1
 funext i;fin_cases i<;>rfl
def ps3(P:Ideal R)(d:ℕ):=deg P ptF/88024^d
def ps5:ℚ:=275520/88024
theorem pwA(P:Ideal R)(d:ℕ):0≤ps3 P d:=
 div_nonneg (rO6 (hFj ..) _) (by positivity)
theorem pti(a:ℕ)(ha:a≤14448):standard (Fin 5) Ω^a≤ptF:=by
 rw[rPD]
 intro f hf
 rw[MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
 rw[ptF,fy4,ba8,MvPolynomial.mem_restrictSupport_iff]
 intro m hm
 have hh:=(Finset.sup_le_iff.mp hf) m hm
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hh
 change m 0+m 1+m 2≤88024∧m 1+2*m 2≤28896∧_
 refine⟨by omega,by omega,?_⟩
 intro i
 fin_cases i
 · change m 3≤3999999+1;omega
 change m 4≤bpB.b;have:=bpB.range;omega
theorem ptb{a:ℕ}(P:Ideal R)(h:standard (Fin 5) Ω^a≤ptF):
  (a:ℚ)^dim P*deg P (standard (Fin 5) Ω)≤deg P ptF:=by
 rw[←deg_pow (ptD _ _)]
 exact k1V P ((ptD _ _).pow a) (hFj slots Ω baw.avW.baD.hHK) h
theorem va6(hp:P.IsPrime)(hd:dim P=d):
  (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω)≤ps3 P d:=by
 have h:=ptb P (pti 14448 le_rfl)
 rw[hd] at h
 rw[div_pow,div_mul_eq_mul_div,ps3]
 exact div_le_div_of_nonneg_right h (by positivity)
theorem psz(hp:P.IsPrime)(hd:dim P=d):
  (14448/88024:ℚ)^d≤ps3 P d:=by
 let D:=standard (Fin 5) Ω
 have hh:0<deg P D:=pta hp.ne_top (ptD ..) (ptC _ _)
 have h:1≤deg P D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol P (List.replicate (dim P) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) D) by omega)
 exact le_trans (le_mul_of_one_le_right (by positivity) h) (va6 hp hd)
theorem va8 : «Y» ≤ ptF := by
 intro f hf
 obtain⟨h₁,h₂,h₃⟩:=(ba9 slots).mp hf
 apply(ba9 slots).mpr
 exact⟨h₁,h₂,fun i=>(h₃ i).trans (by fin_cases i<;>exact Nat.zero_le _)⟩
theorem psS(hp:P.IsPrime)(h:¬dQI P)(hd:dim P=dim (psN P)):
  (bb9:ℚ)*psO P≤ps3 P (dim P):=by
 have hh:=(mnx hp h hd).trans (k1V _ hDM (hFj ..) va8)
 rw[ps3,psO,←hd,←mul_div_assoc]
 exact div_le_div_of_nonneg_right hh (by positivity)
theorem vba(hk:k≤275520)(hs:i₀=3∨i₀=4):segment i₀^k≤ptF:=by
 have hb (f:R) (a:Fin 2→ℕ) (ha:∀i,a i≤baw.avW.baD.hHK i+1)
   (hf:f∈ba8 slots Ω 0 0 a):f∈ptF:=by
  obtain⟨h₁,h₂,h₃⟩:=(ba9 slots).mp hf
  apply(ba9 slots).mpr
  exact⟨h₁.trans (by decide),h₂.trans (by decide),fun i=>(h₃ i).trans (ha i)⟩
 have hbnd:=bpB.bhC
 unfold bpB.b at hbnd
 rcases hs with rfl | rfl
 · rw[segment,←rOM,S,rPy]
   exact fun f hf=>hb f _ (by intro i;fin_cases i<;>simp[baw.avW.baD.hHK];omega) hf
 rw[segment,←ps9,T,rPy]
 exact fun f hf=>hb f _ (by intro i;fin_cases i<;>simp[baw.avW.baD.hHK];omega) hf
theorem va9(hk:k≤275520)(hs:i₀=3∨i₀=4)(hd:dim P=d+1):
  (k:ℚ)*mixed P (segment i₀::List.replicate d «Y») ≤ deg P ptF := by
 have h₁:=hEW.replicate hDM d
 have h₂:amg (segment i₀):=m6V _
 have h₃:amg ptF:=hFj ..
 have hv:=hJu (I:=P) h₁ (by simp[hd]) (h₂.pow k) h₃ (vba hk hs)
 rw[hJv h₁ (by simp[hd]) h₂] at hv
 rw[deg,hd,List.replicate_succ]
 refine le_trans hv ?_
 have h₄:hEW [ptF]:=by simpa[hEW] using h₃
 have hh:=replicate_mono (I:=P) (n:=d) h₄ (by simp[hd]) hDM h₃ va8
 rw[ptn (h₁.cons h₃) (by simp[hd]) (List.perm_append_singleton _ _).symm,
   ptn ((hEW.replicate h₃ d).cons h₃) (by simp[hd]) (List.perm_append_singleton _ _).symm]
 exact hh
theorem psY(hp:P.IsPrime)(he:dim P=dim (psN P)+1)
  (hn:n=1∨(n=bb9∧ ¬ psy P)):
  ps5*(n:ℚ)*psO P≤ps3 P (dim P):=by
 have ha (i:Fin 5) (hs:i=3∨i=4) (hd:dim (rPs i P)=dim (psN P)+1):
   ps5*(n:ℚ)*psO P≤ps3 P (dim P):=by
  have hh:=(mul_le_mul_of_nonneg_left (lAx hp he (he.trans hd.symm) hs hn)
   (show(0:ℚ)≤(275520:ℕ) by norm_num)).trans (va9 (by decide:275520≤275520) hs he)
  push_cast at hh
  unfold ps5 psO ps3
  rw[he,pow_succ]
  apply(le_div_iff₀ (by positivity)).mpr
  convert hh using 1
  field_simp
 rcases rPB hp (by omega) with h|h
 · exact ha 3 (.inl rfl) h
 exact ha 4 (.inr rfl) h
theorem vbd(hp:P.IsPrime)(hd:dim P=2)(ht:dim (psN P)=1)
  (hi:dim (rPs i₀ P)=2)(hs:i₀=3∨i₀=4):
  psO P≤va7 (segment i₀) P 1:=by
 have hu:amg (segment i₀):=m6V _
 have hh:=lAx hp (by rw[hd,ht]) (hd.trans hi.symm) hs (n:=1) (.inl rfl)
 rw[ht,List.replicate_one,Nat.cast_one,one_mul] at hh
 have hv:amg ptF:=hFj ..
 have hx:=hJu (I:=P) (l:=[segment i₀]) (by simpa[hEW] using hu)
  hd.le hDM hv va8
 rw[ptn (hDS hDM hu) hd.le (List.Perm.swap ..),
   ptn (hDS hv hu) hd.le (List.Perm.swap ..)] at hx
 rw[psO,ht,va7,List.replicate_one,←ptF.eq]
 exact div_le_div_of_nonneg_right (hh.trans hx) (by positivity)
theorem vbe(hp:P.IsPrime)(hd:dim P=2)(ht:dim (psN P)=1)
  (hi:dim (rPs 3 P)=2):psO P≤va7 S P 1:=by
 have he:=vbd hp hd ht hi (.inl rfl)
 rwa[segment,←rOM] at he
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{h:ℕ}{cap:ℚ}
def vc5(J:Ideal R):=14860000000*va7 S J 1+29300000*va7 T J 1
private theorem vc9(U:System)(hu:amg U)(hd:dim P=2)(x y:ℕ):
  mixed P [U, «Y» * S^x * T^y] =
   mixed P [«Y»,U] + (x:ℚ)*mixed P [S,U] + (y:ℚ)*mixed P [T,U] := by
 have hl:hEW [U]:=by simpa[hEW] using hu
 rw[ptn (hDS hu ((hDM.mul (geD.pow x)).mul (hGD.pow y))) hd.le
  (List.Perm.swap ..),pto hl hd.le (hDM.mul (geD.pow x)) hGD,
  pto hl hd.le hDM geD]
/-- A smaller second width for the last tier is compensated by the gain in the first. -/
theorem vc8(hp:P.IsPrime)(hd:dim P=2)
  (h₃:gdy P 3)(h₄:gdy P 4):
  rPM S P 1≤1005/1000*va7 S P 1 ∧
  rPM T P 1≤va7 T P 1 ∧
  sjQ P≤vc5 P:=by
 have h₀:=gdM (I:=P) (hDS hDM geD) hd.le
 have hu:=gdM (I:=P) (hDS geD hGD) hd.le
 have hb:275520≤(bpB.b:ℚ):=by
  exact_mod_cast (show 275520≤bpB.b by have:=bpB.bhC;omega)
 have hs:=mul_le_mul_of_nonneg_right hb hu
 simp only[vc5,sjQ,rPM,va7,List.replicate_one,pow_one,rPc,vbb,
  vc9 _ geD hd,vc9 _ hGD hd,rYY hp hd h₄,rY0 hp hd h₃,
  ptn (I:=P) (hDS hGD geD) hd.le (List.Perm.swap ..)]
 push_cast
 refine⟨?_,?_,?_⟩<;>linarith only[h₀,hu,hs]
def vda(cap:ℚ):ℚ:=
 max 14175 (16/10000*(cap/f8Q.p)^2*f8Q.scale/f8Q.p)
def vc6(cap:ℚ)(P:Ideal R):=
 vda cap*ps3 P 2+if sjT P then vc5 P else 0
theorem vc7(hp:P.IsPrime)(hd:dim P=2)(hm:¬ dQI P)
  (hj:dim (psN P)=2)
  (hz:On g w₀ P Γ)(hs:Γ⊆Δ)
  (pk:baE.gip.Agreement g w₀ Δ h)(hn:264940000000000000=Δ.card)(ht:nku h)
  (h₁:ps3 P 2≤cap)(h₂:cap<11*f8Q.p):
  (Γ.card:ℚ)≤(vda cap)*ps3 P 2:=by
 have hm':=psS hp hm (hd.trans hj.symm)
 rw[hd] at hm'
 have hx:=psQ P
 have hp₀:0<f8Q.p:=by norm_num[f8Q.p]
 have he:psO P≤cap/f8Q.p:=by
  apply(le_div_iff₀ hp₀).mpr
  rw[mul_comm]
  exact hm'.trans h₁
 have hy:psO P<11:=he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
 have hv:=sjX hp hj hz hs hy pk hn ht
 have hb:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
 rw[←pow_succ] at hb
 have hr:16/10000*(cap/f8Q.p)^2*f8Q.scale/f8Q.p≤(vda cap):=
  le_max_right _ _
 have hc:baE.gip.nVi 84528≤16/10000*f8Q.scale:=by
  norm_num[baE.gip.nVi,Dual.V,f8Q.scale]
 calc
  _≤_:=hv
  _≤_:=mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
  _≤_:=mul_le_mul_of_nonneg_left hb (by norm_num[f8Q.scale]:(0:ℚ)≤16/10000*f8Q.scale)
  _=(16/10000*(cap/f8Q.p)^2*f8Q.scale/f8Q.p)*(f8Q.p*psO P):=by field_simp
  _≤_:=mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
   ((show(0:ℚ)≤14175 by norm_num).trans (le_max_left _ _))
theorem tKW(hp:P.IsPrime)(hd:dim P=2)
  (pk:baE.gip.Agreement g w₀ Δ h)(ht:nku h)(hn:264940000000000000=Δ.card)
  (hs:Γ⊆Δ)(hz:On g w₀ P Γ)(hb:¬ hEX P)
  (ha:ps3 P 2≤cap)(hc:cap<11*f8Q.p)
  (h₅:sjT P→va7 S P 1≤3160590)
  (h₆:sjT P→va7 T P 1≤35650000):
  (Γ.card:ℚ)≤vc6 cap P:=by
 have h₀:=psz hp hd
 have h₃':=pwA P 2
 have ht':=vcC (P:=P) (d:=1) hGD hd
 have hs':=vcC (P:=P) (d:=1) geD hd
 have h₁:(vda cap)*ps3 P 2≤vc6 cap P:=by
  apply le_add_of_nonneg_right
  split
  · unfold vc5;positivity
  exact le_rfl
 have h₄':14175*ps3 P 2≤(vda cap)*ps3 P 2:=mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
 have h₂:1≤vc6 cap P:=by norm_num at h₀;linarith only[h₀,h₁,h₄']
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · exact le_trans (by simp) h₂
 by_cases hv:gdy P 0
 case neg=>exact(psJ hz hv pk hs).trans h₂
 by_cases h₃:gdy P 3
 case neg=>exact(psZ hz h₃).trans h₂
 by_cases h₄:gdy P 4
 case neg=>exact(pxR hz h₄).trans h₂
 have hh₀:P≤bhv g w₀ z:=fun _ h=>hz z hz' _ h
 have he:=pxO hp hv hh₀
 have hj:=(psT hp).1.trans hd.le
 obtain⟨hs₀,ht₀,hfe⟩:=vc8 hp hd h₃ h₄
 by_cases hh:dQI P
 · have hi:sjT P:=⟨h₃,h₄,ps6 hh⟩
   have h₇:lWr P≠ ⊥ := fun h=>hb ⟨hp,hd,h,hv,hh⟩
   have hf:geN∉P:=by
    intro he
    have hx:=(rSs (d:=1) hp hd h₃ he hh₀).trans (ht₀.trans (h₆ hi))
    norm_num[bb9] at hx
   have hu:=rSL (d:=1) hp hd h₇ hf hz
   rw[vc6,if_pos hi,vc5]
   norm_num[bb9] at hu
   linarith only[hu,ht',hs',h₄',h₃',hs₀,ht₀]
 by_cases hf:dim (psN P)=2
 · exact(vc7 hp hd hh hf hz hs pk hn ht ha hc).trans h₁
 have h₈:dim (psN P)=1:=by omega
 by_cases hL:psy P
 case neg=>
  have hy:=psY (n:=bb9) hp (by rw[hd,h₈]) (.inr ⟨rfl,hL⟩)
  rw[hd] at hy
  norm_num[bb9,ps5] at hy
  norm_num[f8Q.p] at hc
  have ht':=mUk pk ht.high hs hp h₈ hz (by linarith only[ha,hc,hy])
  linarith only[hy,ht',h₄',h₁,h₃']
 have hi:sjT P:=⟨h₃,h₄,hL⟩
 rw[vc6,if_pos hi,vc5]
 by_cases hI:dim (rPs 3 P)=2
 · have hv':=vbe hp hd h₈ hI
   have hu:=sjV pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
   linarith only[hu,h₄',h₃',hv',ht',hs']
 have hu:=rPJ pk ht.high hs hp hd h₈ hI hz (ht₀.trans (h₆ hi))
 have hs₁:=hu.trans hfe
 unfold vc5 at hs₁
 linarith only[hs₁,h₄',h₃']
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.f8Q.Frame
open ahk.Geo
variable[iρ:bpB]
def ps4:ℚ:=(bpB.b:ℚ)/88024
def ps2:ℚ:=4000000/88024
variable(d:Frame)
def vdc:=d.upper*4*ps4*V*d.slope^2/(mid-start)
def vdd:=d.upper*4*ps2*V*d.slope^2/(mid-start)
def vdb:=max 0 (14860000000-(mid-start)*scale/(4*ps4*V*d.slope^2))*d.vdc
def pt4(cap:ℚ):=
 (29300000*d.vdd+Section.vda cap*cap+d.vdb)/scale
theorem hHK{i j:Bin}{M e:ℕ}(hi:i.hi≤8100)(he:e≤15600):
  (nU6 M e i j).vdc≤3160590∧(nU6 M e i j).vdd≤35650000:=by
 have h₁:(i.hi:ℚ)≤8100:=by exact_mod_cast hi
 have h₂:(e:ℚ)≤15600:=by exact_mod_cast he
 have h₃:(bpB.b:ℚ)≤343392:=by exact_mod_cast bpB.range.2
 have h₄:0≤ mid-start:=by norm_num[mid,start]
 have h₅:0≤V:=by norm_num[V]
 constructor
 · refine le_trans (b:=(8100/200)*4*(343392/88024)*V*(15600/1000)^2/(mid-start)) ?_
    (by norm_num[mid,start,V])
   unfold vdc ps4 nU6
   dsimp only
   gcongr
 refine le_trans (b:=(8100/200)*4*(4000000/88024)*V*(15600/1000)^2/(mid-start)) ?_
  (by norm_num[mid,start,V])
 unfold vdd ps2 nU6
 dsimp only
 gcongr
end ahk.Certificate.a9e.f8Q.Frame
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{ls:List Bin}{limit:ℕ}
variable{i j:Bin}{k f h e:ℕ}{L:aeP (value M)}{I₀:Finset (Ideal R)}{box:Ideal R→Finset K}
variable{cap:ℚ}
namespace sjY
variable(q₀:sjY N C j I₀)
include q₀
theorem vde(s:hD7 N G C ((e:ℚ)/1000) L f ls i j)
  (hi:i.hi≤8100)(he:e≤15600)
  (h₄:median<value i.stop)(h₅:median<nUZ j)
  (hc:cap<11*f8Q.p)
  (hall:∀I:Finset (Ideal R),(∀J∈I,pua N C (nUZ j) J 2 median) →
   (∑J∈I,ps3 J 2)≤cap)
  (pk:baE.gip.Agreement g w₀ Γ h)(ht:nku h)(hn:264940000000000000=Γ.card)
  (hs:∀J∈I₀,box J⊆Γ)(hz:∀J∈I₀,On g w₀ J (box J)):
  (∑J∈I₀,((box J).card:ℚ)) ≤
   ((∑i'∈f0B I₀,vbL hEb ((e:ℚ)/1000) i') +
    (f8Q.nU6 M e i j).pt4 cap)*f8Q.scale:=by
 let D:=f8Q.nU6 M e i j
 have h₀:median=f8Q.mid:=by norm_num[median,value,rat,f8Q.mid]
 have h₁:hHU=f8Q.start:=by norm_num[hHU,value,rat,f8Q.start]
 have h₂:hEb.β=f8Q.Frame.ps4:=rfl
 have h₃:hFU.β=f8Q.Frame.ps2:=by norm_num[hFU,hGk.β,f8Q.Frame.ps2]
 have hx:(∑i∈f0B I₀,va7 S i 1)≤D.vdc:=by
  have hu:=vbN (A₀:=f0B I₀) (p₁:=hEb) s h₄ (Or.inl rfl)
   s.hFy.left (fun _ h=>q₀.vc4 h)
  rw[h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
  exact hu
 have hy:(∑i∈f0B I₀,va7 T i 1)≤D.vdd:=by
  have hu:=vbN (A₀:=f0B I₀) (p₁:=hFU) s h₄ (Or.inr rfl)
   s.hFy.right (fun _ h=>q₀.t5c h)
  rw[h₀,h₁,h₃,←mul_assoc,←mul_assoc,←mul_assoc] at hu
  exact hu
 have he':=hall I₀ (fun _ h=>q₀.hLi h₅ h)
 obtain⟨hl,hr⟩:=f8Q.Frame.hHK (M:=M) (j:=j) hi he
 have hs' (J) (hJ:J∈I₀) (hi:sjT J):J∈f0B I₀:=mem_filter.mpr ⟨hJ,hi⟩
 have hh:(∑J∈I₀,((box J).card:ℚ))≤ ∑J∈I₀,vc6 cap J:=by
  apply sum_le_sum
  intro a ha
  apply tKW (q₀.pick a ha).prime (q₀.psC a ha) pk ht hn (hs a ha) (hz a ha) (q₀.non a ha)
   ((single_le_sum (f:=fun J=>ps3 J 2) (fun _ _=>pwA ..) ha).trans he') hc
  · exact fun h=>(single_le_sum (f:=fun J=>va7 S J 1)
     (fun _ hj=>vcC geD (q₀.vc4 hj).size) (hs' a ha h)).trans (hx.trans hl)
  exact fun h=>(single_le_sum (f:=fun J=>va7 T J 1)
    (fun _ hj=>vcC hGD (q₀.t5c hj).size) (hs' a ha h)).trans (hy.trans hr)
 have hy':=mul_le_mul_of_nonneg_left he' (show 0≤(vda cap) from
  (show(0:ℚ)≤14175 by norm_num).trans (le_max_left ..))
 let coeff:=(f8Q.mid-f8Q.start)*f8Q.scale/(4*f8Q.Frame.ps4*f8Q.V*D.slope^2)
 have hpay:(∑a∈f0B I₀,vbL hEb D.slope a)*f8Q.scale =
   coeff * ∑a∈f0B I₀,va7 S a 1:=by
  simp only[vbL,vbK,←mul_sum,←sum_div,h₀,h₁,h₂]
  change (f8Q.mid-f8Q.start)*((∑a∈f0B I₀,va7 S a 1)/
   (4*f8Q.Frame.ps4*f8Q.V*D.slope^2))*f8Q.scale=_
  unfold coeff;ring
 have hnon:0≤ ∑a∈f0B I₀,va7 S a 1:=
  sum_nonneg fun a ha=>vcC geD (q₀.vc4 ha).size
 have hex:(14860000000-coeff)*(∑a∈f0B I₀,va7 S a 1)≤D.vdb:=
  mul_le_mul (le_max_right ..) hx hnon (le_max_left ..)
 simp only[vc6,sum_add_distrib,←sum_filter,vc5,←mul_sum] at hh
 change _≤((∑a∈f0B I₀,vbL hEb D.slope a)+D.pt4 cap)*f8Q.scale
 rw[add_mul,hpay,f8Q.Frame.pt4,div_mul_cancel₀ _ f8Q.Frame.gj8.ne']
 unfold f0B at *
 linarith only[hh,hy',hex,hy]
end sjY
theorem Assignment.pt8(sel:Assignment N C (nUZ j) g w₀ Γ cut)
  (s:hD7 N G C ((e:ℚ)/1000) L f ls i j)
  (hi:i.hi≤8100)(he:e≤15600)
  (h₄:median<value i.stop)(h₅:median<nUZ j)
  (hc:cap<11*f8Q.p)
  (hall:∀I:Finset (Ideal R),(∀J∈I,pua N C (nUZ j) J 2 median) →
   (∑J∈I,ps3 J 2)≤cap)
  (pk:baE.gip.Agreement g w₀ Γ h)(ht:nku h)(hn:264940000000000000=Γ.card):
  ((rYl Γ cut).card:ℚ) ≤
   (pq2 Γ cut (e/1000)+(f8Q.nU6 M e i j).pt4 cap)*f8Q.scale:=by
 let B₀:=rYl Γ cut
 have hs:B₀⊆Γ:=Finset.filter_subset ..
 rw[←pwY (I₀:=B₀.image cut) B₀ cut (fun i hi=>mem_image_of_mem _ hi)]
 exact sel.qs0.vde s hi he h₄ h₅ hc hall pk ht hn (fun _ _ _ hz=>hs (hGb.mp hz).1)
  (fun _ _=>sel.hGc hs)
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Certificate.a9e ahk.Dual
open ahk.Certificate (rat)
open scoped Classical
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:aeP (value M)}
variable{ayn:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{ajC:ℕ→ℕ→ Prop}
variable{a:Certificate.Interval.gio E}{P:Ideal R}
/-- The fifth charge uses the same static bill and a different motion threshold. -/
def vbT(m:aeH):aeH:=
 {m with «Y» := 34265/10000, degree := by norm_num, aaK := 1111/1000}
variable{F:R}{d:ℕ}{H:Flow.Raw}{z:Ideal R→ℚ}
theorem baC.vbU(p:baC P F d)
  (ok:2≤bbi F∨1≤bbi F∧4≤bbh F∨11≤bbh F):
  34265/10000≤ intrinsic F:=by
 rw[p.hXe,Dual.V]
 have ax:(0:ℚ)≤bbh F:=by positivity
 have ay:(0:ℚ)≤bbi F:=by positivity
 rcases ok with hy | ⟨hy,hx⟩ | hx
 · have y:(2:ℚ)≤bbi F:=by exact_mod_cast hy
   linarith only[ax,y]
 · have y:(1:ℚ)≤bbi F:=by exact_mod_cast hy
   have x:(4:ℚ)≤bbh F:=by exact_mod_cast hx
   linarith only[x,y]
 have x:(11:ℚ)≤bbh F:=by exact_mod_cast hx
 linarith only[x,ay]
def ndK(a:Certificate.Interval.gio E)(P:Ideal R):=
 kRc.h4A (vbT a.g) P∧Weak.nUM kRc (vbT a.g) P
theorem ndK.ndM(h:vbh a)(s:kRc.h4A a.g P):
  ndK a P:=by
 obtain⟨F,d,p,hf⟩:=s
 rw[h.1] at hf
 exact⟨⟨F,d,p,le_trans (show(vbT a.g).Y≤oaO by norm_num[vbT,oaO]) hf⟩,
  Weak.nUM.oAH ⟨F,d,p,le_trans (show(vbT a.g).aaK*(vbT a.g).Y≤oaO by
   norm_num[vbT,oaO]) hf⟩⟩
theorem ndK.of_graph(a:Certificate.Interval.gio E)
  (p:baC P F d)(v:bay P F H)
  (hv:dim (ggH P)=3)(hy:1≤bbi F)
  (hn:2≤bbi F∨4≤bbh F):ndK a P:=
 ⟨⟨F,d,p,p.vbU (by omega)⟩,Weak.nUM.vbQ p v hv hy (by norm_num[vbT,h4z])⟩
def vbP(a:Certificate.Interval.gio E)(P:Ideal R)(e:Entry)(w:ℚ):=
 w≠0→ P≠ ⊥ ∧ w=e.G∧ndK a P∧a.g.f*w≤e.N
def nh0(a:Certificate.Interval.gio E)(rows:aeP (value M))(i:Bin)
  (ayn:Finset (Ideal R))(r:Ideal R→Entry)(z:Ideal R→ℚ):=
 (vbT a.g).kC6 (kRc.ahw (vbT a.g)) 3 rows ayn z
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
theorem kRT.m0p(reg:kRT N C E i ayn b r)
  (ss:hEY N G C E rows)(loc:nh3 N C rows ajC l i j)
  (inv:Lens.ido a.g ayn id (fun P=>(r P).N))
  (ok:∀P∈ayn,vbP a P (r P) (z P)):
  nh0 a rows i ayn r z:=by
 have hy:kRc.coeff*3≤(vbT a.g).Y:=by norm_num[kRc,vbT]
 have hc:kRc.Compatible (vbT a.g) E:=
  ⟨a.gc.size,a.gc.agl,a.gc.volume,by norm_num[kRc,vbT,h4z],a.gc.kRm⟩
 have hz:Lens.ido (vbT a.g) ayn id (fun P=>(r P).N):=inv
 have free:kRc.vbf (vbT a.g) ayn id z:=by
  apply Weak.vbR (Q:=vbT a.g) (ax:=b) le_rfl rfl a.gc.volume
  intro P hp hw
  obtain⟨hn,he,hs,_⟩:=ok P hp hw
  refine⟨reg.parent P hp hn,?_,hs.2⟩
  change _=akY (b P) a.g.E*a7k P
  rw[a.gc.agl]
  exact he.trans (reg.jet P hp hn)
 apply ss.nVh loc.lower (F:=vbT a.g)
 apply kRc.vbS (M:=id) (ax:=b) Lens.vbi hy
  ss.weights ss.scale hc ss.box _ _ _ _ _ hz free
 · intro P hp
   by_cases hw:z P=0
   · exact hw.ge
   obtain⟨hn,he,_⟩:=ok P hp hw
   rw[he,reg.jet P hp hn]
   exact kRc.nn ss.scale.aaS (reg.parent P hp hn)
 · exact fun P hp=>(Dual.gcn _).trans (reg.time P hp)
 · intro P hp
   by_cases hw:z P=0
   · rw[hw,mul_zero]
     exact reg.afs P hp
   exact(ok P hp hw).2.2.2
 · exact fun _ _ _ _ _ _ h=>h
 intro P hp hw
 obtain⟨hn,he,hs,_⟩:=ok P hp hw
 exact⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),hs.1,(reg.start P hp hn).1⟩
theorem kRT.nVj(reg:kRT N C E i ayn b r)(he:0<E)
  (ok:∀P∈ayn,vbP a P (r P) (z P)):
  ∀P∈ayn,z P≤2*(r P).H:=by
 intro P hp
 by_cases hn:P= ⊥
 · have h:z P=0:=by by_contra hz;exact(ok P hp hz).1 hn
   rw[h,(reg.idle P hp hn).2.1,mul_zero]
 have h:=reg.hGm hp hn he
 by_cases hz:z P=0
 · linarith only[hz,h.1,h.2.1]
 linarith only[(ok P hp hz).2.1,h.2.1]
end ahk.Geo
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
open a9c
variable{ls:List Bin}{τ:ℚ}{M G k f:ℕ}{L:aeP (value M)}{J P:Ideal R}
variable{a:Certificate.Interval.gio E}
def pq3(u:ℚ)(i:Bin):=
 (628000000000*u+50000000000*rat 200 i.hi)/f8Q.scale
theorem pq3.upper{u:ℚ}(hu:u≤750)(hi:i.hi≤8100):
  pq3 u i≤474/1000:=by
 have h₁:(i.hi:ℚ)≤8100:=by exact_mod_cast hi
 unfold pq3 f8Q.scale rat
 linarith only[hu,h₁]
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)
include q
variable{p:a9c.avX}{b:Certificate.Interval.gio E}{xx:ℕ→ℕ}{n:ℕ}
theorem vcQ(s:hD7 N G C E L f ls i j)
  (hc:idq M i p a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (hn:n≤p.n)(ht:i.stop≤p.tick n):
  (∑P∈hFt N C i Δ cut,hGg hEb E P)≤value (p.row n).C ∧
  (∑P∈hFt N C i Δ cut,hGg hFU E P)≤value (p.row n).C:=by
 have reg:=q.hGt E (fun _=> .base) s.hFQ.gap
 have hu:value i.stop<value (p.tick n+1):=nid (by decide) (Nat.lt_succ_of_le ht)
 have hH:=reg.outer s.hFy s.hFQ.valid hEb Entry.H s.hFy.left reg.first
  (fun P hp he=>(reg.idle P hp he).2.1)
 have hJ:=reg.outer s.hFy s.hFQ.valid hFU Entry.J s.hFy.right reg.second
  (fun P hp he=>(reg.idle P hp he).2.2)
 have hm:=(hc.outer hx hH n hn).prefix hH.nonneg (gcn _) hu
 have hj:=(hc.outer hx hJ n hn).prefix hJ.nonneg (gcn _) hu
 rw[filter_true_of_mem reg.stop] at hm hj
 exact⟨hm,hj⟩
theorem vdf(s:hD7 N G C E L f ls i j)
  (hm:E≤16):
  (∑A∈hGd Δ cut,hF9 N C i A)≤50000000000*rat 200 i.hi +
   nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A)):=by
 let R:=hGd Δ cut
 have hx:=(max_lt_iff.mp (q.children.hFK s)).2.le
 have he:=s.hFy.scale.aaS
 have ht (A) (ha:A∈R):=(hFo N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
 unfold nX0 nXY
 rw[sum_filter]
 apply le_trans _ (add_le_add
  (show 50000000000*q.children.hGF hFU E≤50000000000*rat 200 i.hi by linarith only[hx]) le_rfl)
 unfold Children.hGF
 rw[mul_sum]
 change (∑A∈R,hF9 N C i A) ≤
  (∑A∈R,50000000000*hFU.cfa E (value 170000)
   (hE5 i N C (hFq N C i A)-value 215000) A (nX8 A))+_
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro A ha
 have hc:=(q.kid ha).2.2.2
 unfold hF9
 by_cases hf:nX8 A=1
 · rw[if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
   exact vcs ((hc.resolve_left (fun z=>by have:=z.1;omega)).2) he hm (ht A ha)
 rw[if_neg hf,if_pos hf]
 exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
  (hFU.hFR he (Dual.gcn _) (q.children.nonneg A ha) hc))
theorem vdg(s:hD7 N G C E L f ls i j)
  (hc:idq M i p a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (hn:n≤p.n)(ht:i.stop≤p.tick n)(hm:E≤16):
  (∑P∈hFt N C i Δ cut,hGO N C i E Δ cut P) ≤
   nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A))+pq3 (value (p.row n).C) i*f8Q.scale:=by
 have kar:∀A∈hGd Δ cut,hFq N C i A∈hFt N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (aSG N C i cut) hz)
 unfold hGO hGh hGf
 rw[sum_add_distrib,sum_fiberwise_of_maps_to kar,sum_add_distrib,←mul_sum,←mul_sum]
 obtain⟨h₁,h₂⟩:=q.vcQ s hc hx hn ht
 rw[pq3,div_mul_cancel₀ _ f8Q.Frame.gj8.ne']
 linarith only[h₁,h₂,q.vdf s hm]
theorem vcS(s:hD7 N G C E L f ls i j)
  (hc:idq M i p a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (hn:n≤p.n)(ht:i.stop≤p.tick n)(hm:E≤16)(pick:Ideal R→Family):
  (Δ.card:ℚ) ≤
   (∑P∈hFt N C i Δ cut,(hFn N C i E Δ cut pick P).N)*f8Q.scale +
   (nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A))+pq3 (value (p.row n).C) i*f8Q.scale):=by
 apply le_trans _ (add_le_add le_rfl (q.vdg s hc hx hn ht hm))
 rw[←q.nXV,Finset.sum_mul,←sum_add_distrib]
 exact sum_le_sum fun P hp=>nX1 _ (q.vco s.hFy.scale.aaS P hp)
end Regular
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}
/-- Environmental input per used row. A zero weight needs no screen. -/
structure hEI(a:Certificate.Interval.gio E) (P:Ideal R) (e:Entry) (z:ℚ):Prop where
 base:e.g≠0→kRc.h4A a.g P∧a.g.f*e.g≤e.N
 apx:e.h≠0→hEb.lens.h4A a.h P∧a.h.f*e.h≤e.N
 site:e.g≠0→ Weak.nUM kRc a.g P
 extra:vbP a P e z
/-- Joint physical statement on a given set of sponsors. -/
structure pqV(a:Certificate.Interval.gio E) (N:Net Ω (Fin 5)) (C:ℕ)
  {M:ℕ}(L:aeP (value M))(i:Bin)(Γ Δ:Finset K)(cut:K→Ideal R)
  (ayn:Finset (Ideal R))(r:Ideal R→Entry)(z:Ideal R→ℚ)(u:ℚ):Prop where
 reg:kRT N C E i ayn hGo r
 src:nh1 a N C L i ayn r
 m0p:nh0 a L i ayn r z
 nVj:∀P∈ayn,z P≤2*(r P).H
 height:(∑P∈ayn,(r P).H)≤u∧(∑P∈ayn,(r P).J)≤u
 amv:0≤pq2 Γ cut E∧(∑P∈ayn,(r P).Q)+pq2 Γ cut E<rat 200 i.hi
 net:(Δ.card:ℚ)≤(∑P∈ayn,(r P).N)*f8Q.scale +
  (nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A))+pq3 u i*f8Q.scale)
theorem Regular.pq0{n:ℕ}(q:Regular N C i j g w Γ Δ cut)
  (pk:Agreement g w Γ h)(lo:1097≤h)(hi:h≤1336)
  (ht:264940000000000000=Γ.card)
  (s:hD7 N G C E L f ls i j)(t:kRb a b)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (hn:n≤p.ag9.n)(hstop:i.stop≤p.ag9.tick n)(hm:E≤16)
  (pick:Ideal R→Family)(z:Ideal R→ℚ)
  (ok:∀P∈hFt N C i Δ cut,hEI a P (hFn N C i E Δ cut pick P) (z P)):
  pqV a N C L i Γ Δ cut (hFt N C i Δ cut) (hFn N C i E Δ cut pick)
   z (value (p.ag9.row n).C):=by
 have reg:=q.hGt E pick s.hFQ.gap
 have inv:=q.kRg pk ht ⟨lo,by omega⟩ (.inl ⟨by omega,rfl⟩) _ t.limit t.kRm E pick
 have aav:vcP a (hFt N C i Δ cut) (hFn N C i E Δ cut pick):=
  ⟨inv,fun P hp=>(ok P hp).base,fun P hp=>(ok P hp).apx⟩
 have zuse:∀P∈hFt N C i Δ cut,vbP a P (hFn N C i E Δ cut pick P) (z P):=
  fun P hp=>(ok P hp).extra
 refine⟨reg,reg.vcT s.hFy s.hFQ aav t.base t.gbT.1.1 t.apx
  (fun P hp=>(ok P hp).site),reg.m0p s.hFy s.hFQ inv zuse,
  reg.nVj s.hFy.scale.aaS zuse,q.vcQ s hc hx hn hstop,?_,
  q.vcS s hc hx hn hstop hm pick⟩
 rw[q.hG4 E pick]
 exact q.vcR s
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}
/-- A family grade and an independent Boolean for the fifth charge. -/
structure kRU(a:Certificate.Interval.gio E) (P:Ideal R) (v:Family) (extra:Bool):Prop where
 direction:kRa v P∨v= .front∧hXb.a6J P
 mPz:v= .weak→ Weak.nUM kRc a.g P
 m0p:extra→v.gcl∨ndK a P
variable{extra:Bool}{e:Entry}
theorem kRU.screen(d:kRU a P v extra)(t:kRb a b):
  (v.gcl→kRc.h4A a.g P∧Weak.nUM kRc a.g P) ∧
  (v.gcm→hEb.lens.h4A a.h P):=by
 rcases d.direction with hv|⟨rfl,hv⟩
 · have h:=hv.mWy t.gbT.1
   exact⟨fun g=>⟨h.1 g,t.gate hv d.mPz g⟩,h.2⟩
 exact⟨fun g=>by contradiction,fun _=>hXb.vb5 hv t.gbT.1.2⟩
theorem kRU.use(d:kRU a P e.family extra)(t:kRb a b)
  (hn:P≠ ⊥)(cost:3/100*e.G≤e.N∧303/10000*e.H≤e.N):
  hEI a P e (if extra then e.G else 0):=by
 have screen:=d.screen t
 have hg:a.g.f*e.G≤e.N:=by rw[t.gbT.2.1];exact cost.1
 have hh:a.h.f*e.H≤e.N:=by rw[t.gbT.2.2.1];exact cost.2
 have on:e.g≠0→e.family.gcl:=by
  intro h
  by_contra hh
  exact h (if_neg hh)
 constructor
 · intro h
   exact⟨(screen.1 (on h)).1,by rw[Entry.g,if_pos (on h)];exact hg⟩
 · intro h
   have hl:e.family.gcm:=by
    by_contra hl
    exact h (if_neg hl)
   exact⟨screen.2 hl,by rw[Entry.h,if_pos hl];exact hh⟩
 · intro h
   exact(screen.1 (on h)).2
 intro h
 split_ifs at h ⊢ with hx
 · refine⟨hn,rfl,?_,hg⟩
   exact(d.m0p hx).elim (fun x=>ndK.ndM t.gbT.1 (screen.1 x).1) id
 contradiction
theorem hEI.idle(hv:e.family= .base):hEI a P e 0:=by
 constructor
 · simp[Entry.g,hv,Family.gcl]
 · simp[Entry.h,hv,Family.gcm]
 · simp[Entry.g,hv,Family.gcl]
 exact fun h=>False.elim (h rfl)
theorem Regular.vb4(q:Regular N C i j g w Γ Δ cut)
  (s:hD7 N G C E L f ls i j)(t:kRb a b)(pick:Ideal R→Family)
  (hp:P∈hFt N C i Δ cut)
  (choice:(pick P= .base∧extra=false) ∨
   P≠ ⊥ ∧ hEH p (hFn N C i E Δ cut pick P)∧kRU a P (pick P) extra):
  hEI a P (hFn N C i E Δ cut pick P)
   (if extra then (hFn N C i E Δ cut pick P).G else 0):=by
 rcases choice with ⟨hv,rfl⟩|⟨hn,ho,hv⟩
 · exact hEI.idle (by simp[hFn,hv])
 exact kRU.use (e:=hFn N C i E Δ cut pick P) (by simpa only[hFn,if_neg hn] using hv) t hn (q.kRk s pick hp hn ho)
end ahk.Certificate.a9e.Section
end
end
section
namespace baw.baA.t45
theorem offset{a b c d g:ℚ}(ha:0≤a)(hb:0≤b)(hd:0≤d)
  (hg:0<g)(hc:∀z:ℕ,
   (a+2*z*g+(z:ℚ)^2*d)*(b+2*z*g+(z:ℚ)^2*d)≤(c+2*z*g+(z:ℚ)^2*d)^2):
  a+b≤2*c:=by
 by_contra! h
 have hh:0<2*g*(a+b-2*c):=mul_pos (by positivity) (sub_pos.mpr h)
 obtain⟨z,hz⟩:=exists_nat_gt (c^2/(2*g*(a+b-2*c)))
 have hv:=(div_lt_iff₀ hh).mp hz
 linarith only[hc z,hv,mul_nonneg ha hb,
  mul_nonneg (mul_nonneg (sq_nonneg (z:ℚ)) hd) (sub_nonneg.mpr h.le)]
theorem atw{a b c d g q u v w k:ℚ}(hu:0<u)(hk:0≤k)
  (hd:0≤d)(hw:g=a)(hc:2*c≤b)
  (h:(k*u)*((k*u)*a+w*g)+w*((k*u)*g+w*d)
    + (u*(u*b+k*v*q)+k*v*(u*q+k*v*d)) ≤
    2*((k*u)*(u*c+k*v*g)+w*(u*q+k*v*d))):
  (k*k*u+2*k*(w-k*v))*a≤(k-1)*u*b+2*(w-k*v)*q:=by
 subst g
 apply le_of_mul_le_mul_left _ hu
 linarith only[h,mul_nonneg (sq_nonneg (w-k*v)) hd,
  mul_le_mul_of_nonneg_left hc (mul_nonneg hk (sq_nonneg u))]
theorem t46{p k a b c d e f w v u:ℚ}(hp:0≤p)
  (h₁:(k*k*u+2*k*(w-k*v))*a≤(k-1)*u*c+2*(w-k*v)*e)
  (h₂:(k*k*u+2*k*(w-k*v))*b≤(k-1)*u*d+2*(w-k*v)*f):
  (4*k*(w/2)+k*k*u-2*k*k*v)*(p*a+b) ≤
   (k-1)*u*(2*((p*c+d-(p*e+f))/2)+(p*e+f))+2*(2*(w/2)-k*v)*(p*e+f):=by
 linarith only[mul_le_mul_of_nonneg_left h₁ hp,h₂]
end baw.baA.t45
noncomputable section
namespace baw.baA.t45
open Module MvPolynomial abk.Geometry
open scoped Classical
variable{σ K:Type} [Field K][Fintype σ][Infinite K]
variable{A B C:Submodule K (MvPolynomial σ K)}{P:Ideal (MvPolynomial σ K)}
private theorem suE(h:amg A):hEW [A]:=by simpa[hEW] using h
private theorem suF(hh:dim P=2)(ha:amg A)(hb:amg B):
  mixed P [A,B]=mixed P [B,A]:=
 ptn ((suE hb).cons ha) hh.le (List.Perm.swap _ _ [])
private theorem suD(hh:dim P=2)(ha:amg A)(hb:amg B):
  ∃n:ℕ,mixed P [A,B]=n:=by
 have h:=sxw (I:=P) ((suE hb).cons ha) hh.le
 refine⟨(symbol P [A,B]).toNat,?_⟩
 unfold mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg h]
private theorem side(hh:dim P=2)(ha:amg A)(hc:amg C)(hb:amg B)(i j:ℕ):
  mixed P [A^i*C^j,B]=(i:ℚ)*mixed P [A,B]+j*mixed P [C,B]:=by
 rw[ptm (suE hb) hh.le (ha.pow i) (hc.pow j),
  hJv (suE hb) hh.le ha,hJv (suE hb) hh.le hc]
private theorem other(hh:dim P=2)(ha:amg A)(hb:amg B)(hc:amg C)(i j:ℕ):
  mixed P [A,B^i*C^j]=(i:ℚ)*mixed P [A,B]+j*mixed P [A,C]:=by
 rw[suF hh ha ((hb.pow i).mul (hc.pow j)),side hh hb hc ha,
  suF hh hb ha,suF hh hc ha]
private theorem combine(hh:dim P=2)(ha:amg A)(hb:amg B)(hc:amg C)
  (i j r s:ℕ):
  mixed P [A^i*C^j,B^r*C^s] =
   (i:ℚ)*(r*mixed P [A,B]+s*mixed P [A,C])+j*(r*mixed P [B,C]+s*mixed P [C,C]):=by
 rw[side hh ha hc ((hb.pow r).mul (hc.pow s)),other hh ha hb hc,
  other hh hc hb hc,suF hh hc hb]
theorem balanced(hp:P.IsPrime)(hh:dim P=2)(ha:amg A)(hb:amg B)(hc:amg C)
  (hg:0<mixed P [A,C])(hv:mixed P [B,C]=mixed P [A,C]):
  mixed P [A,A]+mixed P [B,B]≤2*mixed P [A,B]:=by
 apply offset (gdM ((suE ha).cons ha) hh.le)
  (gdM ((suE hb).cons hb) hh.le)
  (gdM (I:=P) ((suE hc).cons hc) hh.le) hg
 intro n
 have h:=svs hp hh ((ha.pow 1).mul (hc.pow n)) ((hb.pow 1).mul (hc.pow n))
 rw[combine hh ha ha hc,combine hh hb hb hc,combine hh ha hb hc,hv] at h
 push_cast at h
 linarith only[h]
variable{U:Submodule K (MvPolynomial σ K)}
theorem aI5(hp:P.IsPrime)(hh:dim P=2)
  (ha:amg A)(hb:amg B)(hu:amg U)(hc:amg C)
  (hv:0<mixed P [U,C])(hw:0<mixed P [A,C])(h₀:mixed P [U,A]=mixed P [A,A])
  (h₁:2*mixed P [A,B]≤mixed P [B,B])(k:ℕ)(hk:0<k):
  (((k:ℚ)/2)*((k:ℚ)/2)*mixed P [U,C]+2*((k:ℚ)/2)*(mixed P [B,C]-((k:ℚ)/2)*mixed P [A,C]))*mixed P [A,A] ≤
   (((k:ℚ)/2)-1:ℚ)*mixed P [U,C]*mixed P [B,B]+2*(mixed P [B,C]-((k:ℚ)/2)*mixed P [A,C])*mixed P [B,U]:=by
 obtain⟨u,eu⟩:=suD hh hu hc
 obtain⟨v,ev⟩:=suD hh ha hc
 obtain⟨w,ew⟩:=suD hh hb hc
 have hx:0<mixed P [A^(k*u)*U^(2*w),C]:=by
  rw[side hh ha hu hc,Nat.cast_mul,←eu]
  have hk':0<(k:ℚ):=by exact_mod_cast hk
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hk' hv) hw)
   (mul_nonneg (Nat.cast_nonneg _) hv.le)
 have hy:mixed P [B^(2*u)*U^(k*v),C]=mixed P [A^(k*u)*U^(2*w),C]:=by
  rw[side hh hb hu hc,side hh ha hu hc]
  simp only[Nat.cast_mul,Nat.cast_ofNat,←eu,←ev,←ew]
  ring
 have ht:=balanced hp hh ((ha.pow (k*u)).mul (hu.pow (2*w))) ((hb.pow (2*u)).mul (hu.pow (k*v))) hc hx hy
 rw[combine hh ha ha hu,combine hh hb hb hu,combine hh ha hb hu] at ht
 simp only[Nat.cast_mul,Nat.cast_ofNat,←eu,←ev,←ew] at ht
 apply atw hv (show 0≤(k:ℚ)/2 by positivity) (gdM ((suE hu).cons hu) hh.le)
  ((suF hh ha hu).trans h₀) h₁
 linarith only[ht]
end baw.baA.t45
end
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw baw.baA baw.avW abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
private theorem t47(hd:dim Z₀=3){A:System}(ha:amg A):
  mixed Z₀ [B₁,B₁,A]≤mixed Z₀ [B₁,B₂,A] ∧
  2*mixed Z₀ [B₁,B₂,A]≤mixed Z₀ [B₂,B₂,A]:=by
 have h:=geM ((gdW ha).cons (gdo 1 1)) hd.le
 rw[sxL hd (gdo 2 2) (gdo 1 1) ha] at h
 have h₀:=gdM (((gdW ha).cons (gdo 1 1)).cons (gdo 1 1)) hd.le
 exact⟨by linarith only[h,h₀],geM ((gdW ha).cons (gdo 2 2)) hd.le⟩
theorem t49(hp:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hn:0<mixed Z₀ [gdh,S,T])(hu:0<mixed Z₀ [B₁,S,T])(k:ℕ)(hk:0<k):
  (((k:ℚ)/2)*((k:ℚ)/2)*mixed Z₀ [gdh,S,T]+2*((k:ℚ)/2)*(mixed Z₀ [B₂,S,T]-((k:ℚ)/2)*mixed Z₀ [B₁,S,T]))*
   mixed Z₀ [B₁,B₁,S] ≤
   (((k:ℚ)/2)-1:ℚ)*mixed Z₀ [gdh,S,T]*mixed Z₀ [B₂,B₂,S] +
    2*(mixed Z₀ [B₂,S,T]-((k:ℚ)/2)*mixed Z₀ [B₁,S,T])*mixed Z₀ [B₂,gdh,S]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let j:=dIt fza Ω
 let e:=fyZ (Generic 1) j
 have hs:=geO hp.dGM
 have h:=rSQ hp.prime hs
 have h₀:=hE9 fza hp.prime h
 rw[hp.size,Fintype.card_fin] at h₀
 have h₁:dim (Z₀.map j)=2:=by unfold j;omega
 have h₂:=_root_.baw.baA.t45.aI5 (hFc fza hp.prime h).1 h₁
  ((gdo 1 1).rSJ (Generic 1) j)
  ((gdo 2 2).rSJ (Generic 1) j) (gdi.rSJ (Generic 1) j)
   (hGD.rSJ (Generic 1) j)
 have he {A B:System} (ha:amg A) (hb:amg B):
   mixed (Z₀.map j) [e A,e B]=mixed Z₀ [A,B,S]:=
  (rSS hp.prime hs ((gdW hb).cons ha) hp.size.le).symm.trans
   (rTt hp.size.le geD ha hb)
 have ht {A:System} (ha:amg A):
   mixed (Z₀.map j) [e A,e T]=mixed Z₀ [A,S,T]:=
  (he ha hGD).trans (ptn (((gdW geD).cons hGD).cons ha)
   hp.size.le ((List.Perm.swap _ _ []).cons _))
 rw[ht gdi,ht (gdo 1 1),ht (gdo 2 2),
  he gdi (gdo 1 1),he (gdo 1 1) (gdo 1 1),
  he (gdo 1 1) (gdo 2 2),he (gdo 2 2) (gdo 2 2),
  he (gdo 2 2) gdi] at h₂
 exact h₂ hn hu (rTq hp.prime hp.size hv).1
  (t47 hp.size geD).2 k hk
theorem t5a(hp:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hn:0<mixed Z₀ [gdh,S,T])(hu:0<mixed Z₀ [B₁,S,T])(k:ℕ)(hk:0<k):
  (((k:ℚ)/2)*((k:ℚ)/2)*mixed Z₀ [gdh,S,T]+2*((k:ℚ)/2)*(mixed Z₀ [B₂,S,T]-((k:ℚ)/2)*mixed Z₀ [B₁,S,T]))*
   mixed Z₀ [B₁,B₁,T] ≤
   (((k:ℚ)/2)-1:ℚ)*mixed Z₀ [gdh,S,T]*mixed Z₀ [B₂,B₂,T] +
    2*(mixed Z₀ [B₂,S,T]-((k:ℚ)/2)*mixed Z₀ [B₁,S,T])*mixed Z₀ [B₂,gdh,T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let j:=dIt fAI Ω
 let e:=fyZ (Generic 1) j
 have hs:=srz hp.dGM
 have h:=rY1 hp.prime hs
 have h₀:=hE9 fAI hp.prime h
 rw[hp.size,Fintype.card_fin] at h₀
 have h₁:dim (Z₀.map j)=2:=by unfold j;omega
 have h₂:=_root_.baw.baA.t45.aI5 (hFc fAI hp.prime h).1 h₁
  ((gdo 1 1).rSJ (Generic 1) j)
  ((gdo 2 2).rSJ (Generic 1) j) (gdi.rSJ (Generic 1) j)
   (geD.rSJ (Generic 1) j)
 have he {A B:System} (ha:amg A) (hb:amg B):
   mixed (Z₀.map j) [e A,e B]=mixed Z₀ [A,B,T]:=
  (sro hp.prime hs ((gdW hb).cons ha) hp.size.le).symm.trans
   (rTt hp.size.le hGD ha hb)
 rw[he gdi geD,he (gdo 1 1) geD,he (gdo 2 2) geD,
  he gdi (gdo 1 1),he (gdo 1 1) (gdo 1 1),
  he (gdo 1 1) (gdo 2 2),he (gdo 2 2) (gdo 2 2),
  he (gdo 2 2) gdi] at h₂
 exact h₂ hn hu (rTq hp.prime hp.size hv).2
  (t47 hp.size hGD).2 k hk
theorem ggo.t48(q:ggo P z Z₀ F d Γ)(hy:bbi F=1)(k:ℕ)(hk:0<k):
  (4*((k:ℚ)/2)*geE Z₀+((k:ℚ)/2)*((k:ℚ)/2)*geF Z₀-2*((k:ℚ)/2)*((k:ℚ)/2)*(geF Z₀*bbh F))*
    geH Z₀ B₁ B₁ ≤
   (((k:ℚ)/2)-1:ℚ)*geF Z₀*(2*geK Z₀+geL Z₀) +
    2*(2*geE Z₀-((k:ℚ)/2)*(geF Z₀*bbh F))*geL Z₀:=by
 have he:mixed Z₀ [B₁,S,T]=geF Z₀*bbh F:=by
  rw[ggv q.law,hy,Nat.cast_one,mul_one,q.law.total]
 have hn:0<mixed Z₀ [gdh,S,T]:=by
  change 0<geF Z₀
  rw[ggv q.law,hy,Nat.cast_one,mul_one]
  exact_mod_cast q.law.pos
 have hu:0<mixed Z₀ [B₁,S,T]:=by
  rw[he]
  exact mul_pos hn (by exact_mod_cast q.total)
 have h₁:=t49 q.parent q.view hn hu k hk
 have h₂:=t5a q.parent q.view hn hu k hk
 rw[←he]
 unfold geK geL geH geE geF
 exact _root_.baw.baA.t45.t46 (Nat.cast_nonneg (α:=ℚ) bb9) h₁ h₂
end ahk.Geo.Flow
end
end
section
namespace ahk.Geo.Flow.m7j.dWq
private theorem carry{q e t d a f s u r z:ℚ}
  (hq:0≤q)(he:0≤e)(hw:2*t≤q)
  (hm:t*u≤2*(q+e)*r)(hd:0≤d)(hf:0≤f)
  (hu:0<u)(hs:d*s≤z*(19636/100000))
  (hp:0<d*(2*a+f)-2*z →
   (d*(2*a+f)-2*z)*u≤(u-4*r)*d*f)
  (hb:0<d*(2*a+f)-2*z →
   2*(d*(2*a+f)-2*z)*r≤(u-4*r)*(z*(19636/100000)-s*d)):
  d*(a*q+f*t+s*e)≤z*(q+19636/100000*e):=by
 by_cases h:0<d*(2*a+f)-2*z
 · have hx:0<u-4*r:=by
    by_contra! h'
    linarith only[mul_pos h hu,hp h,
     mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h' hd) hf]
   apply le_of_mul_le_mul_left _ hx
   linarith only[mul_le_mul_of_nonneg_left hm h.le,
    mul_nonneg (sub_nonneg.mpr (hp h)) (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_right (hb h) he]
 linarith only[mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hq,
  mul_le_mul_of_nonneg_right hs he,mul_le_mul_of_nonneg_left hw (mul_nonneg hd hf)]
theorem m8L{m n q b t:ℚ}(hm:n≤ m)(hn:0<n)
  (hq:0≤q)(he:0≤b-q/2)(hw:2*t≤q)
  (htm:t*(2*m+n*2)≤(2*b+q)*(n*2)):
  (2*m+0*n)*((1+(0)/2)*q+(1-(0)*2)*t+(0)*(b-q/2)) ≤
   ((103/100)*dNn m n)*(q+19636/100000*(b-q/2)):=by
 apply carry (r:=n*2) (u:=2*m+n*2) hq he hw
  (by linarith only[htm]) (by linarith only[hm,hn]) (by norm_num)
  (by linarith only[hm,hn])
 · unfold dNn
   linarith only[hm,hn]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(-3113849/1376392)*n),sq_nonneg n]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(1137735385915/222811616328)*n),sq_nonneg n]
theorem m8P{m n q b t d x:ℚ}
  (hm:n≤ m)(hn:0<n)(hm₀:53≤ m)
  (hd:250≤d)(hs:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (hx:x≤2)(htm:t*(2*m+n*x)≤(2*b+q)*(n*x)):
  (2*m-1)*(q+t)+(1/8)*(b+x*q)≤10452/10000*d*(q+19636/100000*(b-q/2)):=by
 have h₂:=m8L hm hn hq he hw
  (by linarith only[htm,mul_nonneg (show 0≤2*b+q-t by linarith only[hq,he,hw]) (mul_nonneg hn.le (sub_nonneg.mpr hx))])
 have hn₁:0≤q+19636/100000*(b-q/2):=by linarith only[hq,he]
 linarith only[h₂,ht,hq,he,mul_le_mul_of_nonneg_right hx hq,
  mul_le_mul_of_nonneg_right hs hn₁,mul_le_mul_of_nonneg_right hd hn₁]
private theorem aOD{q e t d a f s u v w z:ℚ}
  (hq:0≤q)(he:0≤e)(hw:2*t≤q)
  (hm:t*u≤q*v+e*w)(hd:0≤d)(hf:0≤f)
  (hs:d*s≤z*(19636/100000))
  (hp:0<d*(2*a+f)-2*z →
   0<u-2*v ∧
   (d*(2*a+f)-2*z)*u≤(u-2*v)*d*f ∧
   (d*(2*a+f)-2*z)*w≤(u-2*v)*(z*(19636/100000)-s*d)):
  d*(a*q+f*t+s*e)≤z*(q+19636/100000*e):=by
 by_cases h:0<d*(2*a+f)-2*z
 · obtain⟨h₁,h₂,h₃⟩:=hp h
   apply le_of_mul_le_mul_left _ h₁
   linarith only[mul_le_mul_of_nonneg_left hm h.le,
    mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_right h₃ he]
 linarith only[mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hq,
  mul_le_mul_of_nonneg_right hs he,mul_le_mul_of_nonneg_left hw (mul_nonneg hd hf)]
private theorem t5t{D x:ℕ}{s v k t b q d:ℚ}
  (hx₀:3≤x)(hx₁:x≤5)
  (hs₀:1/100≤ s)(hs₁:s*x≤98/100)
  (ht:0≤t)(hq:0≤q)(he:0≤b-q/2)
  (hpos:0≤v)(hk:11000≤k)
  (hD:300≤(D:ℚ))(hD5:x=5→400≤(D:ℚ))(hd:445≤d)
  (hp:(D:ℚ)*(11699+s*(59370-11699*(x-1:ℚ))) ≤
    (k-(59370-11699*(x:ℚ))/445)*d)
  (ha:(D:ℚ)*((1-s*(x-1:ℚ))*q+(1+s*(x-1:ℚ))*t+s*(b-q/2)) ≤
   (v*d)*(q+19636/100000*(b-q/2))):
  ∃L W:ℕ,1≤W∧W≤L∧x+W≤L+2 ∧
   (D:ℚ)≤L+(W:ℚ)*((x:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤k*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(x:ℚ)-1)*t) ≤
    v*d*(q+19636/100000*(b-q/2)):=by
 have hs:0≤ s:=by linarith only[hs₀]
 have hx':(x:ℚ)≤5:=by exact_mod_cast hx₁
 have hD':=Nat.cast_nonneg (α:=ℚ) D
 have h₁:=Nat.floor_le (show 0≤ s*D by positivity)
 have h₂:=Nat.lt_floor_add_one (s*(D:ℚ))
 let e:=b-q/2-(x-1:ℚ)*(q-t)
 have h₃:=Nat.floor_le (show 0≤ s*D+3/4 by positivity)
 have h₄:=Nat.lt_floor_add_one (s*(D:ℚ)+3/4)
 let W:=if 0≤e then ⌊s*D⌋₊ else ⌊s*D+3/4⌋₊
 have hw₀:(W:ℚ)≤ s*D+3/4:=by
  unfold W
  split<;>linarith only[h₁,h₃]
 have hw₁:(W:ℚ)≤ s*D+1:=by linarith only[hw₀]
 have hw₂:s*D≤(W:ℚ)+1:=by
  unfold W
  split<;>linarith only[h₂,h₄]
 have hw₃:(W:ℚ)*e≤ s*D*e+q:=by
  unfold W
  split
  · exact(mul_le_mul_of_nonneg_right h₁ (by assumption)).trans (le_add_of_nonneg_right hq)
  · have hed: -4*q≤e:=by
     have hx:(3:ℚ)≤x:=by exact_mod_cast hx₀
     unfold e
     linarith only[he,mul_le_mul_of_nonneg_right hx' hq,mul_le_mul_of_nonneg_right hx ht,ht]
    have hh:s*D-1/4≤(⌊s*D+3/4⌋₊:ℚ):=by linarith only[h₄]
    linarith only[mul_le_mul_of_nonpos_right hh (show e≤0 by linarith),hed]
 have hW:1≤W:=by
  exact_mod_cast (show(1:ℚ)≤W by
   linarith only[hw₂,mul_le_mul_of_nonneg_right hs₀ hD',hD])
 have hquota:7/4*(x:ℚ)≤1+(D:ℚ)/50:=by
  by_cases hx:x=5
  · linarith only[hx',hD5 hx]
  have hr:(x:ℚ)≤4:=by exact_mod_cast (show x≤4 by omega)
  linarith only[hr,hD]
 have hxW:x+x*W≤D+1:=by
  exact_mod_cast (show(x:ℚ)+x*W≤D+1 by
   linarith only[hquota,mul_le_mul_of_nonneg_right hs₁ hD',
    mul_le_mul_of_nonneg_left hw₀ (Nat.cast_nonneg (α:=ℚ) x)])
 let L:=D+W-(1+x*W)
 have hL:L+1+x*W=D+W:=by unfold L;omega
 have hLc:(L:ℚ)+1+x*W=D+W:=by exact_mod_cast hL
 refine⟨L,W,hW,by omega,by omega,?_,?_,?_⟩
 · linarith only[hLc]
 · have hδ:0≤59370-11699*(x:ℚ):=by linarith only[hx']
   have hκ:0≤k-(59370-11699*(x:ℚ))/445:=by
    linarith only[hk,Nat.cast_nonneg (α:=ℚ) x]
   linarith only[hLc,hp,mul_le_mul_of_nonneg_right hw₁
    (show 0≤59370-11699*(x-1:ℚ) by linarith only[hx']),
    mul_le_mul_of_nonneg_left hd hδ]
 have hn:0≤q+19636/100000*(b-q/2):=by linarith only[he,hq]
 have hfin:=ha
 unfold e at hw₃
 linarith only[hfin,hw₃,hq,ht,congrArg (· *(q+t)) hLc]
private theorem t5u{D x:ℕ}{s v k m n t b q d:ℚ}
  (hx₀:3≤x)(hx₁:x≤5)
  (hs₀:1/100≤ s)(hs₁:s*x≤98/100)
  (ht:0≤t)(hq:0≤q)(he:0≤b-q/2)
  (hpos:0≤v)(hk:11000≤k)
  (hp₀:0<dNn m n)(hD:300*dNn m n≤445*(D:ℚ))(hD5:x=5→400*dNn m n≤445*(D:ℚ))(hd:445≤d)(hfee:dNn m n≤d)
  (hp:(D:ℚ)*(11699+s*(59370-11699*(x-1:ℚ))) ≤
    (k-(59370-11699*(x:ℚ))/445)*dNn m n)
  (ha:(D:ℚ)*((1-s*(x-1:ℚ))*q+(1+s*(x-1:ℚ))*t+s*(b-q/2)) ≤
   (v*dNn m n)*(q+19636/100000*(b-q/2))):
  ∃L W:ℕ,1≤W∧W≤L∧x+W≤L+2 ∧
   (D:ℚ)≤L+(W:ℚ)*((x:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤k*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(x:ℚ)-1)*t) ≤
    v*d*(q+19636/100000*(b-q/2)):=by
 let J:=max D (if x=5 then 400 else 300)
 have h₀:300≤(J:ℚ):=by
  exact_mod_cast (show 300≤J by unfold J;split<;>omega)
 have h₁ (hx:x=5):400≤(J:ℚ):=by
  exact_mod_cast (show 400≤J by unfold J;rw[if_pos hx];exact le_max_right _ _)
 have h₂:(J:ℚ)*dNn m n≤(D:ℚ)*d:=by
  have h₃:=mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg D)
  have h₄:=mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg D)
  by_cases h:x=5
  · unfold J
    rw[if_pos h,Nat.cast_max,Nat.cast_ofNat,max_mul_of_nonneg _ _ hp₀.le]
    exact max_le h₃ (by linarith only[hD5 h,h₄])
  unfold J
  rw[if_neg h,Nat.cast_max,Nat.cast_ofNat,max_mul_of_nonneg _ _ hp₀.le]
  exact max_le h₃ (by linarith only[hD,h₄])
 have hh {u w:ℚ} (hu:0≤u) (h:(D:ℚ)*u≤w*dNn m n):
   (J:ℚ)*u≤w*d:=by
  apply le_of_mul_le_mul_left _ hp₀
  linarith only[mul_le_mul_of_nonneg_right h (by linarith only[hd]:0≤d),
   mul_le_mul_of_nonneg_right h₂ hu]
 have hp₁:0≤11699+s*(59370-11699*(x-1:ℚ)):=by
  have hx:(x:ℚ)≤5:=by exact_mod_cast hx₁
  linarith only[mul_nonneg (by linarith only[hs₀]:0≤ s)
   (by linarith only[hx]:0≤59370-11699*(x-1:ℚ))]
 have hh₁:=hh hp₁ hp
 have hp₂:0≤(1-s*(x-1:ℚ))*q+(1+s*(x-1:ℚ))*t+s*(b-q/2):=by
  have hs:0≤ s:=by linarith only[hs₀]
  have hx:(3:ℚ)≤x:=by exact_mod_cast hx₀
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith only[hs,hs₁]) hq)
   (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg hs (by linarith only[hx]))) ht))
   (mul_nonneg hs he)
 have hh₂:=hh (w:=v*(q+19636/100000*(b-q/2))) hp₂ (by linarith only[ha])
 obtain⟨L,W,hW,hL,hR,hu,hk',ha'⟩:=t5t (D:=J) (d:=d) hx₀ hx₁ hs₀ hs₁ ht hq he hpos hk
  h₀ h₁ hd hh₁ (by linarith only[hh₂])
 exact⟨L,W,hW,hL,hR,(Nat.cast_le.mpr (show D≤J from le_max_left _ _)).trans hu,hk',ha'⟩
private theorem t5w{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(3)*n≤ m)(hup:m≤(11)*n)
  (hm:100≤2*m+1*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*3*m+3*3*n-2*3*3*(n*3))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*3))*q):
  ∃L W:ℕ,1≤W∧W≤L∧3+W≤L+2 ∧
   2*m+max 0 ((3:ℚ)-2)*n≤L+(W:ℚ)*((3:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(3:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+1*N
 have hD:(D:ℚ)=2*m+1*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((3:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(13/100:ℚ)) (x:=3) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=3*(4*m-15*n)) (v:=2*(2*m-7*n)) (w:=4*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(801220913/177977984)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[mul_nonneg (sub_nonneg.mpr hcut) (sub_nonneg.mpr hup),mul_nonneg (sub_nonneg.mpr hcut) hn.le,mul_nonneg (sub_nonneg.mpr hup) hn.le]
 · linarith only[sq_nonneg (m-(1052791195190/259564719011)*n),sq_nonneg n]
private theorem t5x{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(11)*n≤ m)(hup:m≤(20)*n)
  (hm:100≤2*m+1*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*4*m+4*4*n-2*4*4*(n*3))*t≤(4-1)*n*(2*b+q)+2*(2*m-4*(n*3))*q):
  ∃L W:ℕ,1≤W∧W≤L∧3+W≤L+2 ∧
   2*m+max 0 ((3:ℚ)-2)*n≤L+(W:ℚ)*((3:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(3:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+1*N
 have hD:(D:ℚ)=2*m+1*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((3:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(103/1000:ℚ)) (x:=3) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=4*(4*m-20*n)) (v:=2*(2*m-9*n)) (w:=6*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(11)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[mul_nonneg (sub_nonneg.mpr hcut) (sub_nonneg.mpr hup),mul_nonneg (sub_nonneg.mpr hcut) hn.le,mul_nonneg (sub_nonneg.mpr hup) hn.le]
 · linarith only[sq_nonneg (m-(11)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
private theorem t5v{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(20)*n≤ m)
  (hm:100≤2*m+1*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*3)≤(2*b+q)*(n*3)):
  ∃L W:ℕ,1≤W∧W≤L∧3+W≤L+2 ∧
   2*m+max 0 ((3:ℚ)-2)*n≤L+(W:ℚ)*((3:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(3:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+1*N
 have hD:(D:ℚ)=2*m+1*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((3:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(37/500:ℚ)) (x:=3) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn]
 rw[hD]
 apply aOD (u:=2*m+n*3) (v:=6*n) (w:=6*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(20)*n≤ m:=by linarith only[hp,hlo,hn]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(20)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(20)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
theorem m8Q{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hx:n*3≤ m)
  (hm:100≤2*m+1*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*3)≤(2*b+q)*(n*3))
  (h₃:(4*3*m+3*3*n-2*3*3*(n*3))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*3))*q)
  (h₄:(4*4*m+4*4*n-2*4*4*(n*3))*t≤(4-1)*n*(2*b+q)+2*(2*m-4*(n*3))*q)(h₅:(4*(5/2:ℚ)*m+(5/2:ℚ)*(5/2:ℚ)*n-2*(5/2:ℚ)*(5/2:ℚ)*(n*3))*t≤((5/2:ℚ)-1)*n*(2*b+q)+2*(2*m-(5/2:ℚ)*(n*3))*q):
  ∃L W:ℕ,1≤W∧W≤L∧3+W≤L+2 ∧
   2*m+max 0 ((3:ℚ)-2)*n≤L+(W:ℚ)*((3:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(3:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 by_cases h130:m≤(11)*n
 · exact t5w hn (by linarith only[hx]) h130 hm hM hN hd hfee hq he ht hw h₃
 by_cases h103:m≤(20)*n
 · exact t5x hn (le_of_not_ge h130) h103 hm hM hN hd hfee hq he ht hw h₄
 exact t5v hn (le_of_not_ge h103) hm hM hN hd hfee hq he ht hw htm
private theorem t5A{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(4)*n≤ m)(hup:m≤(35/4)*n)
  (hm:100≤2*m+2*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*3*m+3*3*n-2*3*3*(n*4))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*4))*q):
  ∃L W:ℕ,1≤W∧W≤L∧4+W≤L+2 ∧
   2*m+max 0 ((4:ℚ)-2)*n≤L+(W:ℚ)*((4:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(4:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+2*N
 have hD:(D:ℚ)=2*m+2*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((4:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(197/1000:ℚ)) (x:=4) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=3*(4*m-21*n)) (v:=2*(2*m-10*n)) (w:=4*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(171805996/28976053)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(171805996/28976053)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(972044719043/116757626044)*n),sq_nonneg n]
private theorem t5z{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(35/4)*n≤ m)(hup:m≤(30)*n)
  (hm:100≤2*m+2*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*3*m+3*3*n-2*3*3*(n*4))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*4))*q):
  ∃L W:ℕ,1≤W∧W≤L∧4+W≤L+2 ∧
   2*m+max 0 ((4:ℚ)-2)*n≤L+(W:ℚ)*((4:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(4:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+2*N
 have hD:(D:ℚ)=2*m+2*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((4:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(69/500:ℚ)) (x:=4) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=3*(4*m-21*n)) (v:=2*(2*m-10*n)) (w:=4*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(35/4)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[mul_nonneg (sub_nonneg.mpr hcut) (sub_nonneg.mpr hup),mul_nonneg (sub_nonneg.mpr hcut) hn.le,mul_nonneg (sub_nonneg.mpr hup) hn.le]
 · linarith only[sq_nonneg (m-(35/4)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
private theorem t5y{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(30)*n≤ m)
  (hm:100≤2*m+2*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*4)≤(2*b+q)*(n*4)):
  ∃L W:ℕ,1≤W∧W≤L∧4+W≤L+2 ∧
   2*m+max 0 ((4:ℚ)-2)*n≤L+(W:ℚ)*((4:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(4:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+2*N
 have hD:(D:ℚ)=2*m+2*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((4:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(19/200:ℚ)) (x:=4) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn]
 rw[hD]
 apply aOD (u:=2*m+n*4) (v:=8*n) (w:=8*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(30)*n≤ m:=by linarith only[hp,hlo,hn]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(30)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(30)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
theorem m8R{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hx:n*4≤ m)
  (hm:100≤2*m+2*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*4)≤(2*b+q)*(n*4))
  (h₃:(4*3*m+3*3*n-2*3*3*(n*4))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*4))*q)
  (h₄:(4*4*m+4*4*n-2*4*4*(n*4))*t≤(4-1)*n*(2*b+q)+2*(2*m-4*(n*4))*q)(h₅:(4*(5/2:ℚ)*m+(5/2:ℚ)*(5/2:ℚ)*n-2*(5/2:ℚ)*(5/2:ℚ)*(n*4))*t≤((5/2:ℚ)-1)*n*(2*b+q)+2*(2*m-(5/2:ℚ)*(n*4))*q):
  ∃L W:ℕ,1≤W∧W≤L∧4+W≤L+2 ∧
   2*m+max 0 ((4:ℚ)-2)*n≤L+(W:ℚ)*((4:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14900*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(4:ℚ)-1)*t) ≤
    (10452/10000)*d*(q+19636/100000*(b-q/2)):=by
 by_cases h197:m≤(35/4)*n
 · exact t5A hn (by linarith only[hx]) h197 hm hM hN hd hfee hq he ht hw h₃
 by_cases h138:m≤(30)*n
 · exact t5z hn (le_of_not_ge h197) h138 hm hM hN hd hfee hq he ht hw h₃
 exact t5y hn (le_of_not_ge h138) hm hM hN hd hfee hq he ht hw htm
private theorem t5F{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(5)*n≤ m)(hup:m≤(197/20)*n)
  (hm:100≤2*m+3*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*(5/2:ℚ)*m+(5/2:ℚ)*(5/2:ℚ)*n-2*(5/2:ℚ)*(5/2:ℚ)*(n*5))*t≤((5/2:ℚ)-1)*n*(2*b+q)+2*(2*m-(5/2:ℚ)*(n*5))*q):
  ∃L W:ℕ,1≤W∧W≤L∧5+W≤L+2 ∧
   2*m+max 0 ((5:ℚ)-2)*n≤L+(W:ℚ)*((5:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤13500*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(5:ℚ)-1)*t) ≤
    (10354/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+3*N
 have hD:(D:ℚ)=2*m+3*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((5:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(49/250:ℚ)) (x:=5) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=(5/2:ℚ)*(4*m-45/2*n)) (v:=2*(2*m-11*n)) (w:=3*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(505357027/78473636)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(505357027/78473636)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(7577989691945/832095489904)*n),sq_nonneg n]
private theorem t5E{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(197/20)*n≤ m)(hup:m≤(1009/100)*n)
  (hm:100≤2*m+3*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*3*m+3*3*n-2*3*3*(n*5))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*5))*q):
  ∃L W:ℕ,1≤W∧W≤L∧5+W≤L+2 ∧
   2*m+max 0 ((5:ℚ)-2)*n≤L+(W:ℚ)*((5:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤13500*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(5:ℚ)-1)*t) ≤
    (10354/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+3*N
 have hD:(D:ℚ)=2*m+3*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((5:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(39/200:ℚ)) (x:=5) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=3*(4*m-27*n)) (v:=2*(2*m-13*n)) (w:=4*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(197/20)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(197/20)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(197/20)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
private theorem t5D{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(1009/100)*n≤ m)(hup:m≤(1057/100)*n)
  (hm:100≤2*m+3*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*3*m+3*3*n-2*3*3*(n*5))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*5))*q):
  ∃L W:ℕ,1≤W∧W≤L∧5+W≤L+2 ∧
   2*m+max 0 ((5:ℚ)-2)*n≤L+(W:ℚ)*((5:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤13500*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(5:ℚ)-1)*t) ≤
    (10354/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+3*N
 have hD:(D:ℚ)=2*m+3*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((5:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(193/1000:ℚ)) (x:=5) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=3*(4*m-27*n)) (v:=2*(2*m-13*n)) (w:=4*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(1009/100)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(1009/100)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(1009/100)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
private theorem t5C{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(1057/100)*n≤ m)(hup:m≤(25/2)*n)
  (hm:100≤2*m+3*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*3*m+3*3*n-2*3*3*(n*5))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*5))*q):
  ∃L W:ℕ,1≤W∧W≤L∧5+W≤L+2 ∧
   2*m+max 0 ((5:ℚ)-2)*n≤L+(W:ℚ)*((5:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤13500*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(5:ℚ)-1)*t) ≤
    (10354/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+3*N
 have hD:(D:ℚ)=2*m+3*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((5:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(93/500:ℚ)) (x:=5) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn,hup]
 rw[hD]
 apply aOD (u:=3*(4*m-27*n)) (v:=2*(2*m-13*n)) (w:=4*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn,hup]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(1057/100)*n≤ m:=by linarith only[hp,hlo,hn,hup]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(1057/100)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(1057/100)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
private theorem t5B{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hlo:(25/2)*n≤ m)
  (hm:100≤2*m+3*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:(4*3*m+3*3*n-2*3*3*(n*5))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*5))*q):
  ∃L W:ℕ,1≤W∧W≤L∧5+W≤L+2 ∧
   2*m+max 0 ((5:ℚ)-2)*n≤L+(W:ℚ)*((5:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤13500*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(5:ℚ)-1)*t) ≤
    (10354/10000)*d*(q+19636/100000*(b-q/2)):=by
 let D:=M+3*N
 have hD:(D:ℚ)=2*m+3*n:=by unfold D;push_cast;rw[hM,hN]
 have heq:2*m+max 0 ((5:ℚ)-2)*n=(D:ℚ):=by rw[hD];norm_num
 rw[heq]
 apply t5u (s:=(1/8:ℚ)) (x:=5) Dp Dp
  (by norm_num) (by norm_num) ht hq he (by norm_num) (by norm_num)
  (by unfold dNn;linarith only[hn,hlo])
  (by rw[hD];unfold dNn;linarith only[hn,hlo])
  (by rw[hD];intro hx;first | contradiction | (unfold dNn;linarith only[hn,hlo])) hd hfee
 · rw[hD]
   unfold dNn
   linarith only[hlo,hn]
 rw[hD]
 apply aOD (u:=3*(4*m-27*n)) (v:=2*(2*m-13*n)) (w:=4*n) hq he hw
  (by linarith only[htm]) (by linarith only[hm]) (by norm_num)
 · unfold dNn
   linarith only[hlo,hn]
 intro hp
 unfold dNn at hp ⊢
 have hcut:(25/2)*n≤ m:=by linarith only[hp,hlo,hn]
 refine⟨by linarith only[hcut,hn],?_,?_⟩
 · linarith only[sq_nonneg (m-(25/2)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
 · linarith only[sq_nonneg (m-(25/2)*n),mul_nonneg (sub_nonneg.mpr hcut) hn.le,sq_nonneg n]
theorem m8S{m n q b t d:ℚ}{M N:ℕ}
  (hn:0<n)(hx:n*5≤ m)
  (hm:100≤2*m+3*n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:445≤d)(hfee:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*5)≤(2*b+q)*(n*5))
  (h₃:(4*3*m+3*3*n-2*3*3*(n*5))*t≤(3-1)*n*(2*b+q)+2*(2*m-3*(n*5))*q)
  (h₄:(4*4*m+4*4*n-2*4*4*(n*5))*t≤(4-1)*n*(2*b+q)+2*(2*m-4*(n*5))*q)(h₅:(4*(5/2:ℚ)*m+(5/2:ℚ)*(5/2:ℚ)*n-2*(5/2:ℚ)*(5/2:ℚ)*(n*5))*t≤((5/2:ℚ)-1)*n*(2*b+q)+2*(2*m-(5/2:ℚ)*(n*5))*q):
  ∃L W:ℕ,1≤W∧W≤L∧5+W≤L+2 ∧
   2*m+max 0 ((5:ℚ)-2)*n≤L+(W:ℚ)*((5:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤13500*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(5:ℚ)-1)*t) ≤
    (10354/10000)*d*(q+19636/100000*(b-q/2)):=by
 by_cases h196:m≤(197/20)*n
 · exact t5F hn (by linarith only[hx]) h196 hm hM hN hd hfee hq he ht hw h₅
 by_cases h195:m≤(1009/100)*n
 · exact t5E hn (le_of_not_ge h196) h195 hm hM hN hd hfee hq he ht hw h₃
 by_cases h193:m≤(1057/100)*n
 · exact t5D hn (le_of_not_ge h195) h193 hm hM hN hd hfee hq he ht hw h₃
 by_cases h186:m≤(25/2)*n
 · exact t5C hn (le_of_not_ge h193) h186 hm hM hN hd hfee hq he ht hw h₃
 exact t5B hn (le_of_not_ge h186) hm hM hN hd hfee hq he ht hw h₃
end ahk.Geo.Flow.m7j.dWq
end
section
namespace ahk.Geo.Flow.m7j.dWq
set_option backward.isDefEq.respectTransparency false
open ahk.Dual ahk.Plane ahk.gc6
def t5h(x:ℕ):ℚ:=if x=5 then 10354/10000 else 10452/10000
def t5f(x:ℕ):ℚ:=if x=5 then 13500 else 14900
theorem t5j(x:ℕ):0<t5h x:=by unfold t5h;split<;>norm_num
theorem t5i(x:ℕ):10354/10000≤t5h x:=
 by unfold t5h;split<;>norm_num
theorem t5g(x:ℕ):0<t5f x:=by unfold t5f;split<;>norm_num
variable{q b t m n z g K A:ℚ}{x M N h:ℕ}
theorem kSe(hi:Index b q)(hA:0≤A):
  A*(q+19636/100000*(b-q/2))≤(A/a θ)*gc6.jet θ b q:=by
 have h:19636/100000*A/c θ≤A/a θ:=by
  norm_num[θ,c,a]
  linarith only[hA]
 apply le_trans _ (hi.factor Dual.slope h (le_refl _))
 exact le_of_eq (by ring)
theorem span_le(hg:Plane.fee θ m n≤g)(hm:n≤ m):
  dNn m n≤gbL g:=by
 have hb:val 610000000*g≤gbL g:=le_max_right _ _
 norm_num[val,Certificate.rat,unit] at hb
 norm_num[Plane.fee,θ] at hg
 unfold dNn
 linarith only[hb,hm,hg]
theorem m9r(hh:h≤1144)(hx:x≤5)(hi:Index b q)
  (hm:n≤ m)(hn:0<n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hg:Plane.fee θ m n=g)(h₀:53≤g)(htop:73≤z)(hz:g≤z)(hK:t5f x≤K)
  (ht:0≤t)(hw:2*t≤q)(htm:t*(2*m+n*x)≤(2*b+q)*(n*x))
  (hxn:n*x≤ m)
  (hsh:∀k:ℕ,0<k →
   (4*((k:ℚ)/2)*m+((k:ℚ)/2)*((k:ℚ)/2)*n-2*((k:ℚ)/2)*((k:ℚ)/2)*(n*x))*t≤(((k:ℚ)/2)-1:ℚ)*n*(2*b+q)+2*(2*m-((k:ℚ)/2)*(n*x))*q):
  (x≤2∧(2*m-1)*(q+t)+(1/8)*(b+x*q) ≤
    ((t5h x*gbL z)/a θ)*gc6.jet θ b q) ∨
  ∃L W:ℕ,hEF h x L W m n (K*gbL z) ∧
    ((L:ℚ)-W)*(q+t)+W*(b+1/2*q+(2*(x:ℚ)-1)*t)≤((t5h x*gbL z)/a θ)*gc6.jet θ b q:=by
 have hm₀:=h₀.trans (hg.ge.trans (Dual.slope.hJt hm))
 have hd:445≤gbL z:=by
  have hb:val 610000000*z≤gbL z:=le_max_right _ _
  norm_num[val,Certificate.rat,unit] at hb
  linarith only[htop,hb]
 have hs:=span_le (hg.le.trans hz) hm
 have hd₀:0≤gbL z:=le_trans (by norm_num) hd
 have hr:=kSe hi (mul_nonneg (t5j x).le hd₀)
 have hkd:=mul_le_mul_of_nonneg_right hK hd₀
 by_cases h₂:x≤2
 · left
   refine⟨h₂,le_trans ?_ hr⟩
   rw[t5h,if_neg (by omega)]
   exact m8P hm hn hm₀ (by linarith only[hd]) hs hi.pos hi.base ht hw (by exact_mod_cast h₂) htm
 right
 have h₃:3≤x:=by omega
 have hs₃:=hsh 6 Dp
 have hs₄:=hsh 8 Dp
 have hs₅:=hsh 5 Dp
 simp only[Nat.cast_ofNat,show(6:ℚ)/2=3 by norm_num] at hs₃
 simp only[Nat.cast_ofNat,show(8:ℚ)/2=4 by norm_num] at hs₄
 simp only[Nat.cast_ofNat] at hs₅
 have hg':=hg
 norm_num[Plane.fee,θ] at hg'
 interval_cases x
 · simp only[Nat.cast_ofNat] at htm hxn hs₃ hs₄ hs₅ ⊢
   obtain⟨L,W,hW,hL,hR,hu,hk,ha⟩:=m8Q hn hxn (by linarith only[hg',h₀,hxn,hn]) hM hN hd hs hi.pos hi.base ht hw htm hs₃ hs₄ hs₅
   exact⟨L,W,hEF.aN9 hh Dp Dp hW hL hR hu (hk.trans hkd),ha.trans hr⟩
 · simp only[Nat.cast_ofNat] at htm hxn hs₃ hs₄ hs₅ ⊢
   obtain⟨L,W,hW,hL,hR,hu,hk,ha⟩:=m8R hn hxn (by linarith only[hg',h₀,hxn,hn]) hM hN hd hs hi.pos hi.base ht hw htm hs₃ hs₄ hs₅
   exact⟨L,W,hEF.aN9 hh Dp Dp hW hL hR hu (hk.trans hkd),ha.trans hr⟩
 · simp only[Nat.cast_ofNat] at htm hxn hs₃ hs₄ hs₅ ⊢
   obtain⟨L,W,hW,hL,hR,hu,hk,ha⟩:=m8S hn hxn (by linarith only[hg',h₀,hxn,hn]) hM hN hd hs hi.pos hi.base ht hw htm hs₃ hs₄ hs₅
   exact⟨L,W,hEF.aN9 hh Dp Dp hW hL hR hu (hk.trans hkd),ha.trans hr⟩
end ahk.Geo.Flow.m7j.dWq
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
variable{Z₀:Ideal R}{F:R}{d:ℕ}{k u l w:ℚ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem t5k(q:baC Z₀ F d)(hp:Z₀.IsPrime)(hd:dim Z₀=3)
  (hi:lWr Z₀= ⊥)(hv:dim (ggH Z₀)=3)(hx:1≤bbh F)
  (hy:bbi F=1)(hu:0≤u)(hl:0≤l):
  row (bbh F) (bbi F) (m7Q F) k u l w (geH Z₀) ≤
   u*(geL Z₀+geH Z₀ B₁ B₁)+l*(geK Z₀+1/2*geL Z₀+(2*(bbh F:ℚ)-1)*geH Z₀ B₁ B₁)+
   a5d k*extra (bbh F) (bbi F) (geE Z₀) (geF Z₀) w:=by
 have hs:=geO hi
 have hw:=suv hp hd hv
 rw[sui q] at hw
 have hₓ:(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have hU:geH Z₀ U S=(d:ℚ)*bbi F:=(geJ hp hd hs gdi).trans q.value
 have hL:geH Z₀ B₁ S=(d:ℚ)*bbh F:=(geJ hp hd hs (gdo ..)).trans q.total
 have hM:geH Z₀ B₂ S=2*geE Z₀:=by
  rw[geJ hp hd hs (gdo ..),geE];ring
 have hv':geH Z₀ B₂ U=geL Z₀:=rfl
 rw[row,hU,hL,hM,hv',sui q]
 apply add_le_add
 · apply add_le_add
   · apply mul_le_mul_of_nonneg_left _ hu
     rw[hy,Nat.cast_one]
     exact le_of_eq (by ring)
   apply mul_le_mul_of_nonneg_left _ hl
   linarith only[sus hd]
 rw[extra,ggv q]
 exact le_of_eq (by ring)
end
section
open baw baw.baA abk.Geometry ahk.Dual m7j
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀:Ideal R}{F:R}{d h:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
open m7j.dWq
theorem ggo.t5e(q:ggo P z Z₀ F d Γ)(aKV:m7i Z₀ F Γ h)
  {L W:ℕ}{k v:ℚ}(hy:bbi F=1)
  (hf:hEF h (bbh F) L W (geE Z₀) (geF Z₀) k)(hv:0≤v)
  (hr:((L:ℚ)-W)*(geL Z₀+geH Z₀ (frame 1 1) (frame 1 1))+
    W*(geK Z₀+1/2*geL Z₀+(2*(bbh F:ℚ)-1)*geH Z₀ (frame 1 1) (frame 1 1))≤v*gc6.jet θ (geK Z₀) (geL Z₀)):
  a5d k*z.N*aae.scale≤ inflate*aae.p*z.I*v:=by
 have h₀:=hf.dSc
 have hh:=(aKV L W k hy hf).trans (t5k q.law q.parent.prime q.parent.size
  q.parent.dGM q.view q.total hy h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.ajE
  (z.N*aae.scale) |>.trans he) (m7S k)]
theorem ggo.t5n(q:ggo P z Z₀ F d Γ)(aKV:m7i Z₀ F Γ h)
  (hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)(hnn:0≤z.N)
  {u c:ℚ}(hK:t5f (bbh F)≤c)(hP:(P.L₀:ℚ)≤c)
  (hu:z.G≤u)(hmin:75≤z.G∨73≤u):
  a5d (c*gbL u)*z.N*aae.scale ≤
   inflate*aae.p*z.I*((t5h (bbh F)*gbL u)/Plane.a θ):=by
 have hv:=div_nonneg (mul_nonneg (t5j (bbh F)).le (gbO u).le) Dual.slope.ap.le
 have hd:gbL z.G≤gbL u:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hu (gcn _))
 have hi:a5d (c*gbL u)*z.N*aae.scale ≤
   a5d (P.L₀*gbL z.G)*z.N*aae.scale:=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (m7e ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L₀)).trans
    (mul_le_mul_of_nonneg_right hP (gbO u).le))) hnn) aae.gj8.le
 by_cases hz:53≤z.G
 · obtain⟨hw,hw',hm,hn,hxn⟩:=q.agt hy
   have ho:=ggu q.parent.size
   have hg:=(ggy q.parent.size).trans q.size
   obtain⟨M,hM⟩:=ggt q.parent.size
   have hN:(d:ℚ)=geF Z₀:=by rw[ggv q.law,hy,Nat.cast_one,mul_one]
   rcases m7j.dWq.m9r hh hx (ggz q.parent.size) ho hn hM hN hg hz (by rcases hmin with h|h<;>linarith only[h,hu]) hu hK hw hw' hm hxn (q.t48 hy) with
    ⟨hs,hcharge⟩ | ⟨L,W,hf,hcharge⟩
   · have ha:53≤geE Z₀:=hz.trans (hg.ge.trans (Dual.slope.hJt ho))
     have h₂:2*geE Z₀≤gbL z.G:=by
      have ht:=m7j.span_le hg.le ho
      unfold dNn at ht
      linarith only[ht,hn,ho]
     have he:max 0 ((bbh F:ℚ)-2)=0:=
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast hs))
     exact hi.trans (q.m9q hy
      (.cut (D:=2*geE Z₀) (by omega) hy.le (by linarith only[ha]) h₂ (by rw[he,zero_mul,add_zero]))
      hv hcharge)
   exact q.t5e aKV hy hf hv hcharge
 have hu':73≤u:=hmin.resolve_left (by linarith only[hz])
 have hd₁:gbL z.G≤324:=by
  unfold gbL
  apply max_le (by norm_num)
  norm_num[val,Certificate.rat,unit]
  linarith only[hz]
 have hd₂:445≤gbL u:=by
  have h:val 610000000*u≤gbL u:=le_max_right _ _
  norm_num[val,Certificate.rat,unit] at h
  linarith only[hu',h]
 have hm:1413/1000*gbL z.G≤t5h (bbh F)*gbL u:=by
  linarith only[hd₁,hd₂,mul_le_mul_of_nonneg_right (t5i (bbh F))
   (gbO u).le]
 exact(hi.trans (q.m65 hx hy)).trans (mul_le_mul_of_nonneg_left
  (div_le_div_of_nonneg_right hm Dual.slope.ap.le)
  (((ggz q.parent.size).ggD Dual.slope).trans q.factor))
end
end ahk.Geo.Flow
end
noncomputable section
namespace ahk.Certificate.a9e.Section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
open m7j
namespace h5m
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
open m7j.dWq
variable(q:h5m g w t Γ h P r ρ)
include q
theorem t5p(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  {b:Phase}(hc:2*max (59883+(b.L₀:ℚ)) ((513+b.L₀)/θ)≤b.L₂)(ht:gdb b h)
  (hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)
  {z u k:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨73≤z)
  (h₀:0≤u)(hk:t5f (bbh F)≤k)(hp:(b.L₀:ℚ)≤k)
  (hu:u*inflate*aae.p*(4*ρ)*t5h (bbh F)≤aae.scale*Plane.a θ):
  r.G/2+m7d u k z*r.N≤r.H:=by
 obtain⟨Γ',c,hpast⟩:=q.aNw hv p hb hn hc ht hy hx
 have ht':=c.t5n hpast hh hy hx q.nonneg hk hp hz hmin
 rw[m68] at ht'
 have hv':=div_nonneg (mul_nonneg (t5j (bbh F)).le (gbO z).le) Dual.slope.ap.le
 have h₁:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.first
  (mul_nonneg m66.le aae.p_pos.le)) hv'
 have h₂:=ht'.trans h₁
 change a5d (k*gbL z)*r.N*aae.scale≤_ at h₂
 rw[←mul_div_assoc] at h₂
 have ht₁:=(le_div_iff₀ Dual.slope.ap).mp h₂
 rw[add_comm,←le_sub_iff_add_le,m7d,div_mul_eq_mul_div]
 apply(div_le_iff₀ (gbO _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos aae.gj8 Dual.slope.ap)
 linarith only[mul_le_mul_of_nonneg_left ht₁ h₀,mul_le_mul_of_nonneg_right hu
  (mul_nonneg (sub_nonneg.mpr q.front) (gbO z).le)]
theorem t5o(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)
  {z u:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨73≤z)(h₀:0≤u)
  (hu:u*inflate*aae.p*(4*ρ)*t5h (bbh F)≤aae.scale*Plane.a θ):
  r.G/2+m7d u (t5f (bbh F)) z*r.N≤r.H:=by
 refine q.t5p hv p hb hn balance (arY hl hh) hh hy hx hz hmin h₀ le_rfl ?_ hu
 unfold t5f
 split<;>norm_num[phase]
theorem t5l(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F=5)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨73≤z)(hρ:ρ≤343000/88024):
  r.G/2+m7d 7977 13500 z*r.N≤r.H:=by
 have hrate:(7977:ℚ)*inflate*aae.p*(4*ρ)*t5h (bbh F)≤aae.scale*Plane.a θ:=by
  norm_num[t5h,hx,inflate,aae.p,aae.scale,Plane.a,θ]
  linarith only[hρ]
 simpa only[t5f,if_pos hx] using
  q.t5o hv p hb hn hl hh hy (by omega) hz hmin (by norm_num) hrate
theorem t5m(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤4)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨73≤z)(hρ:ρ≤343000/88024):
  r.G/2+m7d 7902 14900 z*r.N≤r.H:=by
 have he:bbh F≠5:=by omega
 have hrate:(7902:ℚ)*inflate*aae.p*(4*ρ)*t5h (bbh F)≤aae.scale*Plane.a θ:=by
  norm_num[t5h,he,inflate,aae.p,aae.scale,Plane.a,θ]
  linarith only[hρ]
 simpa only[t5f,if_neg he] using
  q.t5o hv p hb hn hl hh hy (by omega) hz hmin (by norm_num) hrate
end h5m
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
open m7j
namespace h5m
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
open m7j.dWq
theorem t5q{ρ:ℚ}{b u:ℕ}(hρ:ρ≤(b:ℚ)/88024)
  (hu:u*b≤2736218433):
  (u:ℚ)*(10003/10000)*2130706433*(4*ρ)*(10354/10000) ≤
   1000000000000000*(28896/88024-(28896/88024)^2/2):=by
 have hb:(u:ℚ)*b≤2736218433:=by exact_mod_cast hu
 linarith only[hb,mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg u)]
theorem t5r{ρ:ℚ}{b u:ℕ}(hρ:ρ≤(b:ℚ)/88024)
  (hu:u*b≤2710563112):
  (u:ℚ)*(10003/10000)*2130706433*(4*ρ)*(10452/10000) ≤
   1000000000000000*(28896/88024-(28896/88024)^2/2):=by
 have hb:(u:ℚ)*b≤2710563112:=by exact_mod_cast hu
 linarith only[hb,mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg u)]
/-- Move from the full live account at any legitimate physical coefficients.
    The first quota has to be rederived if the actual B changes. -/
theorem t5s(hp:Parent P false)(hc:On g w P Γ)(hs:Γ⊆t)
  (ht:gc8 g w t h)
  (hreserve:r.N*f8Q.scale+586300000000*r.H+41700000000*r.J≤Γ.card)
  (hsize:a7k P=r.G)
  (hi:hDJ P≤4*ρ*(r.H-r.G/2))
  (hj:ggq P≤4*(4000000/88024)*(r.J-r.G/2))
  (hf:r.G/2≤r.H)(hb:r.G/2≤r.J)(hl:r.H≤1460)(hr:r.J≤1460)
  (hn:0≤r.N)(hρ:ρ≤4):
  h5m g w t Γ h P r ρ:=by
 have h₀:=(hDI hp).trans hsize.le
 exact⟨hp,hc,hs,ht,by linarith only[hreserve,h₀,hf,hb],
  hsize,hi,by linarith only[hj,hr,h₀],hf,hl,hn,hρ⟩
variable(q:h5m g w t Γ h P r ρ)
include q
theorem m7f(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F=5)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨73≤z)
  {b u:ℕ}(hρ:ρ≤(b:ℚ)/88024)(hu:u*b≤2736218433):
  r.G/2+m7d (u:ℚ) 13500 z*r.N≤r.H:=by
 have hrate:(u:ℚ)*inflate*aae.p*(4*ρ)*t5h (bbh F)≤aae.scale*Plane.a θ:=by
  norm_num[t5h,hx,inflate,aae.p,aae.scale,Plane.a,θ]
  have h₀:=t5q hρ hu
  norm_num at h₀
  exact h₀
 simpa only[t5f,if_pos hx] using
  q.t5o hv p hb hn hl hh hy (by omega) hz hmin (Nat.cast_nonneg u) hrate
theorem m7g(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤4)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨73≤z)
  {b u:ℕ}(hρ:ρ≤(b:ℚ)/88024)(hu:u*b≤2710563112):
  r.G/2+m7d (u:ℚ) 14900 z*r.N≤r.H:=by
 have he:bbh F≠5:=by omega
 have hrate:(u:ℚ)*inflate*aae.p*(4*ρ)*t5h (bbh F)≤aae.scale*Plane.a θ:=by
  norm_num[t5h,he,inflate,aae.p,aae.scale,Plane.a,θ]
  have h₀:=t5r hρ hu
  norm_num at h₀
  exact h₀
 simpa only[t5f,if_neg he] using
  q.t5o hv p hb hn hl hh hy (by omega) hz hmin (Nat.cast_nonneg u) hrate
end h5m
end ahk.Certificate.a9e.Section
end
end
section
namespace ahk.Geo.Flow.vu2
open ahk.Dual
variable{m n x t q e y g:ℚ}
/-- Interpolating the two adjacent half-integral shears loses at most
    n²/16 in the quadratic term. -/
private theorem bGl(hn:0<n)(hx:1≤x)(hy:n≤2*y)
  (ht:0≤t)
  (hs:∀k:ℕ,0<k →
   (4*((k:ℚ)/2)*m+((k:ℚ)/2)*((k:ℚ)/2)*n-2*((k:ℚ)/2)*((k:ℚ)/2)*(n*x))*t ≤
   (((k:ℚ)/2)-1)*n*(2*e+2*q)+2*(2*m-((k:ℚ)/2)*(n*x))*q):
  (4*y*m-(2*x-1)*(y^2+n^2/16))*t ≤
   n*((4*m-2*y*(x-1)-2*n)*q+(2*y-2*n)*e):=by
 let k:= ⌊2*y/n⌋₊
 have hg:1≤2*y/n:=(le_div_iff₀ hn).mpr (by linarith)
 have hk:0<k:=Nat.floor_pos.mpr hg
 have hu:0≤y-k/2*n:=by
  have hh:(k:ℚ)≤2*y/n:=Nat.floor_le (by linarith)
  linarith only[(le_div_iff₀ hn).mp hh]
 have hv:0≤(k/2*n+n/2)-y:=by
  have hh:2*y/n<k+1:=Nat.lt_floor_add_one _
  linarith only[(div_lt_iff₀ hn).mp hh]
 have hz:0≤(2*x-1)*t:=mul_nonneg (by linarith) ht
 have h₁:=hs k hk
 have h₂:=hs (k+1) (Nat.succ_pos _)
 rw[Nat.cast_add,Nat.cast_one] at h₂
 apply le_of_mul_le_mul_left _ hn
 linarith only[mul_le_mul_of_nonneg_left h₁ (mul_nonneg hv hn.le),
  mul_le_mul_of_nonneg_left h₂ (mul_nonneg hu hn.le),
  mul_nonneg (mul_nonneg hz hn.le) (sq_nonneg (k/2*n+n/4-y))]
private theorem vu3(hn:0<n)(hm:6*n≤ m)
  (hx:x≤4)(hy:y=247/1000*m+n/2)(hg:Plane.fee θ m n=g):
  let D:=4*y*m-(2*x-1)*(y^2+n^2/16)
  0<D ∧
  g*(4*m-2*y*(x-1)-2*n)≤1475/1000*D ∧
  g*(2*y-2*n)≤(1475/1000*19636/100000)*D:=by
 dsimp only
 have h₀:=sq_nonneg (m-6*n)
 have h₁:=mul_nonneg (sub_nonneg.mpr hm) hn.le
 have h₂:0<n^2:=by positivity
 have hv:0≤1475/1000*(y^2+n^2/16)-g*y:=by
  rw[hy,←hg]
  norm_num[Plane.fee,θ]
  linarith only[h₀,h₁,h₂]
 have hm₀:0<4*y*m-7*(y^2+n^2/16):=by
  rw[hy]
  linarith only[h₀,h₁,h₂]
 have hq:g*(4*m-6*y-2*n)≤1475/1000*(4*y*m-7*(y^2+n^2/16)):=by
  rw[hy,←hg]
  norm_num[Plane.fee,θ]
  linarith only[h₀,h₁,h₂]
 have he:g*(2*y-2*n)≤(1475/1000*19636/100000)*(4*y*m-7*(y^2+n^2/16)):=by
  rw[hy,←hg]
  norm_num[Plane.fee,θ]
  linarith only[h₀,h₁,h₂]
 have hd:=mul_nonneg (sub_nonneg.mpr hx) (show 0≤y^2+n^2/16 by positivity)
 refine⟨by linarith only[hd,hm₀],?_,by linarith only[hd,he]⟩
 linarith only[hq,mul_nonneg (sub_nonneg.mpr hx) hv]
theorem weight(hn:0<n)(hx:1≤x)(hx':x≤4)
  (hq:0≤q)(he:0≤e)(ht:0≤t)(hw:2*t≤q)
  (hg:Plane.fee θ m n=g)
  (hs:∀k:ℕ,0<k →
   (4*((k:ℚ)/2)*m+((k:ℚ)/2)*((k:ℚ)/2)*n-2*((k:ℚ)/2)*((k:ℚ)/2)*(n*x))*t ≤
   (((k:ℚ)/2)-1)*n*(2*e+2*q)+2*(2*m-((k:ℚ)/2)*(n*x))*q):
  g*t≤1475/1000*n*(q+19636/100000*e):=by
 by_cases hm:6*n≤ m
 · let y:=247/1000*m+n/2
   have hl:n≤2*y:=by unfold y;linarith only[hm,hn]
   have h:=bGl hn hx hl ht hs
   obtain⟨hd,hq',he'⟩:=vu3 hn hm hx' (rfl:y=_) hg
   have h₀:0≤g:=by rw[←hg];norm_num[Plane.fee,θ];linarith only[hm,hn]
   apply le_of_mul_le_mul_left _ hd
   linarith only[mul_le_mul_of_nonneg_left h h₀,
    mul_le_mul_of_nonneg_right hq' (mul_nonneg hn.le hq),
    mul_le_mul_of_nonneg_right he' (mul_nonneg hn.le he)]
 rw[←hg]
 norm_num[Plane.fee,θ]
 linarith only[mul_le_mul_of_nonneg_right (le_of_not_ge hm) ht,mul_le_mul_of_nonneg_left hw hn.le,
   mul_nonneg hn.le ht,mul_nonneg hn.le he]
end ahk.Geo.Flow.vu2
noncomputable section
namespace ahk.Geo.Flow
open Module Submodule baw baw.baA baw.avW abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
private theorem vu4{n t s q g:ℚ}
  (hi:gc6.Index s q)(hn:0<n)
  (hm:g*t≤1475/1000*n*(q+19636/100000*(s-q/2))):
  g*t*Plane.a θ≤1475/1000*n*gc6.jet θ s q:=by
 have he:=mul_nonneg hn.le hi.base
 norm_num[gc6.jet,gc6.c,Plane.a,θ]
 linarith only[he,hm]
theorem ggo.vu5(q:ggo P z Z₀ F d Γ)(hy:bbi F=1)
  (hx:bbh F≤4):
  z.G*(bbg F:ℚ)*Plane.a θ≤1475/1000*inflate*z.I:=by
 obtain⟨ht,hw,_,hn,_⟩:=q.agt hy
 have hi:=ggz q.parent.size
 have hg:=(ggy q.parent.size).trans q.size
 have hm:=vu2.weight (m:=geE Z₀) hn (by exact_mod_cast q.total:(1:ℚ)≤bbh F)
  (by exact_mod_cast hx) hi.pos hi.base ht hw hg (by
    intro k hk
    linarith only[q.t48 hy k hk])
 have ha:=vu4 hi hn hm
 rw[sui q.law] at ha
 have hd:(d:ℚ)=geF Z₀:=by rw[ggv q.law,hy,Nat.cast_one,mul_one]
 rw[hd] at ha
 have hb:=mul_le_mul_of_nonneg_left q.factor (by positivity:0≤1475/1000*geF Z₀)
 have hc:=ha.trans hb
 have hz:0≤z.G:=q.size ▸ hDI q.parent
 have he:=mul_nonneg (mul_nonneg (mul_nonneg hn.le hz) (Nat.cast_nonneg (bbf F))) Dual.slope.ap.le
 apply le_of_mul_le_mul_left _ hn
 norm_num[m7Q,bb9,aae.p] at hc
 linarith only[hc,he]
end ahk.Geo.Flow
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open MvPolynomial (degreeOf aeval)
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
/-- A bound proportional to the parameter degree, even beyond the front cut. -/
theorem hG8.m8C(q:hG8 g w t Γ h P r ρ)
  (p:baC P F d)(hx:bbh F≤4)(hy:bbi F=1)
  (ha:bbf F≤450000)(hb:1≤bbg F):
  r.N≤836/1000*(bbg F:ℚ):=by
 suffices hc:Γ.card≤836000000000000*bbg F by
  have hh:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr hc)
  norm_num[f8Q.scale] at hh
  linarith only[hh]
 obtain⟨H,l⟩:=Flow.h5o p.prime.ne_zero
 by_cases he:F∣Flow.bb4 H
 · obtain⟨G,j⟩:=Slope.h5B l he p q.bnd.cover
   obtain⟨u,B,V,J,a,i⟩:=q.h5x
   have hF:=j.first.trans_le ha
   have ht:=i.h5G q.bnd.subset j.dZ7 (j.width.trans_le hx) (j.slope.trans hy)
    hF (j.second.symm ▸ hb) j.second.le j.afs
   unfold a6J.a6M.p at ht
   omega
 have hi (i:Fin 5):degreeOf i (Flow.bb4 H)≤degreeOf i F:=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm=>MvPolynomial.degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hu:bbh (Flow.bb4 H)≤bbh F:=Finset.sup_mono l.small
 let R₀:=Slope.det F (Flow.bb4 H)
 have hA:bbf R₀≤900000:=(Slope.h5q 3).trans
  ((Nat.add_le_add ha ((hi 3).trans ha)).trans (by decide))
 have hB:bbg R₀≤bbg F+bbg F:=
  (Slope.h5q 4).trans (Nat.add_le_add le_rfl (hi 4))
 have hW:degreeOf 2 R₀=0:=
  Nat.eq_zero_of_le_zero ((Slope.h5q 2).trans (by have:=hi 2;rw[p.free] at *;omega))
 have hY:=Slope.h5r hy.le ((hi 1).trans hy.le)
 have hx':bbh F≤6:=by omega
 have hX:=Slope.h5s hx' (hu.trans hx')
 have hN:=Slope.amA p.prime hy he
 have hz (z) (hz:z∈Γ):aeval (point g w z) R₀=0:=by
  have hF:=q.bnd.cover z hz F p.mem
  dsimp only[R₀]
  rw[Slope.det,map_sub,map_mul,map_mul,Flow.h5A,
   l.zeros _ _ _ hF,hF,map_zero,mul_zero,zero_mul,sub_self]
 have hq:=q.h5C (D:=11) hz hN hW hY (hA.trans_lt (by decide)) hX (by decide) (by decide)
 unfold bb9 at hq
 omega
namespace h5m
theorem m7h(q:h5m g w t Γ h P r ρ)
  {b u:ℕ}(hρ:ρ≤(b:ℚ)/88024)(hu:u*b≤2172607795)
  {A:Phase}{T:Finset K}(v:ggo A (aqL r P) P F d T)
  (hy:bbi F=1)(hx:bbh F≤4)
  (hc:r.N≤836/1000*(bbg F:ℚ)):
  r.G/2+Dual.val (225*u)*r.G*r.N≤r.H:=by
 have h₁:0≤r.G:=(hDI q.parent).trans_eq q.size
 have h₂:=mul_le_mul_of_nonneg_left hc h₁
 have h₃:=v.vu5 hy hx
 rw[m68] at h₃
 change r.G*(bbg F:ℚ)*Plane.a θ≤_ at h₃
 have h₄:=q.first.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hρ (by norm_num:(0:ℚ)≤4)) (sub_nonneg.mpr q.front))
 have h₅:(u:ℚ)*b≤2172607795:=by exact_mod_cast hu
 have h₆:=mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr q.front)
 norm_num[Plane.a,θ,inflate] at h₃
 norm_num[Dual.val,rat,Dual.unit]
 linarith only[mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg u),
  mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg u),
  mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg u),h₆,q.front]
end h5m
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.gil
/-- b is the numerator of the physical coefficient B, with denominator 88024. -/
def Config.aEg(c:Config)(b:ℕ)(p:af2):Prop:=
 11186≤p.tax.L₀∧c.old4*b≤2172607795∧c.old5*b≤2005011016 ∧
  c.hot4*b≤2710563112∧c.hot5*b≤2736218433
instance (c:Config) (b:ℕ) (p:af2):Decidable (c.aEg b p):=by
 unfold Config.aEg;infer_instance
def kRG(b:ℕ):Config:=
 ⟨2172607795/b,2005011016/b,2710563112/b,2736218433/b⟩
theorem kSd{b:ℕ}{p:af2}(h:11186≤p.tax.L₀):
  (kRG b).aEg b p:=
 ⟨h,Nat.div_mul_le_self _ _,Nat.div_mul_le_self _ _,
   Nat.div_mul_le_self _ _,Nat.div_mul_le_self _ _⟩
end ahk.Certificate.a9e.a9c.aAy.gil
namespace ahk.Certificate.a9e.Section.h5m
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open a9c.aAy.gil
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
variable{b k:ℕ}{c:Config}{law:af2}
private theorem m69{b u:ℕ}(hu:u*b≤2172607795):
  (u:ℚ)*inflate*aae.p*(4*((b:ℚ)/88024))*(1304/1000)≤aae.scale*Plane.a θ:=by
 have h:(u:ℚ)*b≤2172607795:=by exact_mod_cast hu
 norm_num[inflate,aae.p,aae.scale,Plane.a,θ]
 linarith only[h]
private theorem m7a{b u:ℕ}(hu:u*b≤2005011016):
  (u:ℚ)*inflate*aae.p*(4*((b:ℚ)/88024))*(1413/1000)≤aae.scale*Plane.a θ:=by
 have h:(u:ℚ)*b≤2005011016:=by exact_mod_cast hu
 norm_num[inflate,aae.p,aae.scale,Plane.a,θ]
 linarith only[h]
variable(q:h5m g w t Γ h P r ρ)
include q
theorem m67{u j:ℕ}{z v:ℚ}(hρ:ρ≤(b:ℚ)/88024)
  (hj:11186≤j)(hv:0≤v)
  (hf:a5d (phase.L₀*gbL r.G)*r.N*aae.scale ≤
    inflate*aae.p*(aqL r P).I*((v*gbL r.G)/Plane.a θ))
  (hr:(u:ℚ)*inflate*aae.p*(4*((b:ℚ)/88024))*v≤aae.scale*Plane.a θ)
  (hz:r.G≤z):r.G/2+m7d u j z*r.N≤r.H:=by
 have hd:gbL r.G≤gbL z:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hz (gcn _))
 have hl:(phase.L₀:ℚ)≤(j:ℚ):=by exact_mod_cast (show phase.L₀≤j from hj)
 have hn:=m7e (mul_le_mul hl hd (gbO _).le (Nat.cast_nonneg _))
 have hi:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn q.nonneg)
  aae.gj8.le).trans hf
 rw[m68] at hi
 have hw:=q.first.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hρ (by norm_num:(0:ℚ)≤4)) (sub_nonneg.mpr q.front))
 have h₀:=mul_le_mul_of_nonneg_left hw (mul_nonneg m66.le aae.p_pos.le)
 have h₁:=mul_nonneg (mul_nonneg m66.le aae.p_pos.le)
  (mul_nonneg (show 0≤4*((b:ℚ)/88024) by positivity) (sub_nonneg.mpr q.front))
 have hx:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hv) Dual.slope.ap.le
 have ht:=hi.trans (mul_le_mul h₀ hx
  (div_nonneg (mul_nonneg hv (gbO _).le) Dual.slope.ap.le) h₁)
 rw[←mul_div_assoc] at ht
 have h₂:=(le_div_iff₀ Dual.slope.ap).mp ht
 rw[add_comm,←le_sub_iff_add_le,m7d,div_mul_eq_mul_div]
 apply(div_le_iff₀ (gbO _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos aae.gj8 Dual.slope.ap)
 linarith only[mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg u),mul_le_mul_of_nonneg_right hr
  (mul_nonneg (sub_nonneg.mpr q.front) (gbO z).le)]
theorem m7b(pc:c.aEg b law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤4)
  (hw:r.N≤836/1000*(bbg F:ℚ))
  (hk:k=9∨k=11∨k=15)(hc:r.N≤Dual.val (lEe k)):
  aAy.gil.Profile c law r k:=by
 have ht:=arY hl hh
 obtain⟨Γ',v,_⟩:=q.aNw hv p hb hn balance ht hy (hx.trans (by decide))
 refine⟨by unfold aAy.gil.allowed;omega,hc,fun _=>q.m7h hρ pc.2.1 v hy hx hw,?_,by intro;omega,?_⟩
 · intro z hz
   rw[Config.factor,if_neg (by omega:k≠10)]
   exact q.m67 hρ pc.1 (by norm_num:(0:ℚ)≤1304/1000)
    (v.m64 hx hy) (m69 pc.2.1) hz
 intro _ z hz hmin
 exact q.m7g hv p hb hn hl hh hy hx hz hmin hρ pc.2.2.2.1
theorem m7c(pc:c.aEg b law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F=5)
  (hc:r.N≤265):aAy.gil.Profile c law r 10:=by
 have ht:=arY hl hh
 obtain⟨Γ',v,_⟩:=q.aNw hv p hb hn balance ht hy hx.le
 refine⟨by decide,?_,fun h=>(h rfl).elim,?_,?_,by intro;omega⟩
 · change r.N≤Dual.val (265*unit)
   rw[gcq,Nat.cast_ofNat];exact hc
 · intro z hz
   exact q.m67 hρ pc.1 (by norm_num:(0:ℚ)≤1413/1000)
    (v.m65 hx.le hy) (m7a pc.2.2.1) hz
 intro _ z hz hmin
 exact q.m7f hv p hb hn hl hh hy hx hz hmin hρ pc.2.2.2.2
end ahk.Certificate.a9e.Section.h5m
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.gil
open ahk.Dual ahk.Geo
open baw baw.baA abk.Geometry
structure hJL(c:Config) (p:af2) (P:Ideal R) (r:Entry) (k:ℕ):Prop where
 gbX:Profile c p r k
 weak:k=10→m8z .weak P
 front:k=11∨k=15→hXb.a6J P∧(r.N≤val 668300000∨hXb.h4n P)
 avN:k=11→val 668300000<r.N
variable{ak5:f8P}{r:Entry}{c:Config}{k:ℕ}{P:Ideal R}
variable{sc:Score}{m:avX}{s:Script}
theorem hJL.gUz(z:hJL c ak5.ag9.law P r k)
  (hc:Section.idn ak5 (source r k)):Corners ak5.ag9 r k:=by
 intro i hi ht
 obtain⟨_,H,_,hg,hh,hC,_⟩:=hc i hi ht
 refine⟨hC,?_,?_,?_⟩
 · intro he;subst k
   exact⟨hg,hh⟩
 · intro he;subst k
   have hN:=not_le.mpr (z.avN rfl)
   have h':¬ ((source r 11).family= .front∧(source r 11).N≤val 668300000):=
    fun a=>hN a.2
   rw[if_neg h'] at H
   exact H
 intro he;subst k;exact hh
/-- Verify the four trees independently.  Only tree 15 carries an explicit
    initial upper endpoint in the script. -/
def kSb(c:Config)(m:avX)(sc:Score)(k:ℕ)(s:Script):Prop:=
 s.kind=k∧(s.kind=15→2*(m.row m.n).h≤ s.first)∧c.fits m sc s=true
instance (c:Config) (m:avX) (sc:Score) (k:ℕ) (s:Script):
  Decidable (kSb c m sc k s):=by unfold kSb;infer_instance
def kRD(c:Config)(m:avX)(sc:Score):Prop:=
 ∀k,allowed k→ ∃s,kSb c m sc k s
theorem kRD.kRI{s9 s10 s11 s15:Script}
  (h9:kSb c m sc 9 s9)(h10:kSb c m sc 10 s10)
  (h11:kSb c m sc 11 s11)(h15:kSb c m sc 15 s15):
  kRD c m sc:=by
 rintro k (rfl|rfl|rfl|rfl)
 · exact⟨_,h9⟩
 · exact⟨_,h10⟩
 · exact⟨_,h11⟩
 exact⟨_,h15⟩
theorem kRD.kRt(gWy:kRD c ak5.ag9 sc)(h:f8O ak5.ag9 r)
  (z:hJL c ak5.ag9.law P r k)
  (hc:Section.idn ak5 (source r k))(hj:m8A ak5.ag9.law r):
  gij sc (output r k) (extra r k):=by
 obtain⟨s,hk,hi,hs⟩:=gWy k z.gbX.kind
 subst k
 exact h.kRt z.gbX (z.gUz hc) hj hi hs
end ahk.Certificate.a9e.a9c.aAy.gil
namespace ahk.Certificate.a9e.Section.hG8
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open a9c.aAy.gil
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
variable{b:ℕ}{c:Config}{law:af2}
variable(q:hG8 g w t Γ h P r ρ)
include q
theorem m8B
  (pc:c.aEg b law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hy:bbi F=1)(hx:bbh F≤5)
  (hc:r.N≤265):
  ∃k,aAy.gil.hJL c law P r k:=by
 by_cases he:bbh F=5
 · refine⟨10,q.bnd.m7c pc hρ hv p hb hn q.low q.high hy he hc,?_,?_,?_⟩
   · exact fun _=>⟨F,d,p,hy.ge,he.ge,hb⟩
   · intro;omega
   intro;omega
 have he':bbh F≤4:=by omega
 have buy (k:ℕ) (hk:k=9∨k=11∨k=15) (hn':r.N≤Dual.val (lEe k)):
   aAy.gil.Profile c law r k:=q.bnd.m7b pc hρ hv p hb hn q.low q.high hy he'
    (q.m8C p he' hy (q.h5D hv p) hb) hk hn'
 rcases q.h5v p he' hy (q.h5D hv p) hb with h₀|h₀
 · exact⟨9,buy 9 (by decide) h₀,by intro;omega,by intro;omega,by intro;omega⟩
 rcases le_or_gt r.N (Dual.val 668300000) with hlow|hhigh
 · exact⟨15,buy 15 (by decide) hlow,by intro;omega,fun _=>h₀,by intro;omega⟩
 have hc':r.N≤Dual.val (lEe 11):=by
  change r.N≤Dual.val (265*unit)
  rw[gcq,Nat.cast_ofNat];exact hc
 exact⟨11,buy 11 (by decide) hc',by intro;omega,fun _=>h₀,fun _=>hhigh⟩
end ahk.Certificate.a9e.Section.hG8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual a9c a9c.aAy.gil
open scoped Classical
variable[iρ:bpB]
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
variable{E:ℚ}{a a':Certificate.Interval.gio E}{k b:ℕ}{c:Config}
variable{p:af2}{ak5:f8P}{sc:aAy.gil.Score}
/-- For grade ten the first inequality is tested on a weak span, the tariff
uses the front value, and the fifth charge is the actual value of G. -/
theorem ndL(u:aAy.gil.hJL c p P r k)
  (τ:kRb a a')(hn:P≠ ⊥)
  (cost:3/100*r.G≤r.N∧303/10000*r.H≤r.N):
  hEI a P (output r k) (extra r k):=by
 by_cases h₉:k=9
 · subst k
   exact hEI.idle rfl
 by_cases h₁₀:k=10
 · subst k
   have f:kRa .weak P:=u.weak rfl
   have s:=f.mWy τ.gbT.1
   have hg:a.g.f*r.G≤r.N:=by rw[τ.gbT.2.1];exact cost.1
   have hh:a.h.f*r.H≤r.N:=by rw[τ.gbT.2.2.1];exact cost.2
   constructor
   · simp[Entry.g,output,grade,Family.gcl]
   · exact fun _=>⟨s.2 (by decide),hh⟩
   · simp[Entry.g,output,grade,Family.gcl]
   exact fun _=>⟨hn,rfl,ndK.ndM τ.gbT.1 (s.1 (by decide)),hg⟩
 have hk:k=11∨k=15:=by have hl:=u.gbX.kind;unfold aAy.gil.allowed at hl;omega
 have hp:kRU a P (output r k).family false:=by
  have hv:(output r k).family= .front:=by simp[output,grade,h₉]
  exact⟨Or.inr ⟨hv,(u.front hk).1⟩,by simp[hv],by simp⟩
 rw[aAy.gil.extra,if_neg h₁₀]
 exact hp.use τ hn cost
theorem hG8.kRt(q:hG8 g w t Γ h P r ρ)
  (pc:c.aEg b ak5.ag9.law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hy:bbi F=1)(hx:bbh F≤5)(hc:r.N≤265)
  (gWy:kRD c ak5.ag9 sc)(obs:f8O ak5.ag9 r)
  (cap:∀k,aAy.gil.hJL c ak5.ag9.law P r k→idn ak5 (source r k))
  (proj:m8A ak5.ag9.law r)
  (τ:kRb a a')(hne:P≠ ⊥)
  (cost:3/100*r.G≤r.N∧303/10000*r.H≤r.N):
  ∃k,aAy.gil.hJL c ak5.ag9.law P r k ∧
   hEI a P (output r k) (extra r k) ∧
   gij sc (output r k) (extra r k):=by
 obtain⟨k,z⟩:=q.m8B pc hρ hv p hb hn hy hx hc
 exact⟨k,z,ndL z τ hne cost,gWy.kRt obs z (cap k z) proj⟩
end ahk.Certificate.a9e.Section
end
end
