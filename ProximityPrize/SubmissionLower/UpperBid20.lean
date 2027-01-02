import ProximityPrize.SubmissionLower.FrontSmall20
import ProximityPrize.SubmissionLower.RoadPay20
import ProximityPrize.SubmissionLower.FifthShiftStackInt20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 48000000
set_option maxRecDepth 36000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo.hXb
open baw baw.baA baw.avW abk.Geometry Finset
open scoped Classical
variable{F:R}{P:Ideal R}{d:ℕ}{Q:aeH}
theorem dFI:hXb hEb.m:=by
 constructor
 · exact_mod_cast (show 235000≤bpB.b from le_trans (by decide) bpB.range.1)
 · exact_mod_cast bpB.range.2
theorem kRd(F:R):hEb.lens.h4x F=rate hEb.m F:=by
 change hEb.rate F=_
 have he:(adu hEb.o baw.avW.baD.hHK 0:ℚ)+1 =
   (hEb.m:ℚ):=by exact_mod_cast hEb.lim
 rw[hGk.rate,fy9,he,rate,unit,mul_div_assoc]
 rfl
theorem vcI(h:h4n P)(hn:F≠0)(hm:F∈P)(hz:MvPolynomial.degreeOf 2 F=0):
  1026/1000*hXd≤hEb.lens.h4x F:=by
 obtain⟨A,d,p,hf⟩:=h
 refine le_trans ?_ (hEb.lens.dvd ((p.test F hz).mp hm) hn)
 rw[kRd]
 exact dFI.avN p hf
theorem vcV(h:h4n P)(hy:Q.Y=hXd):
  hEb.lens.h4A Q P:=by
 obtain⟨F,d,p,hf⟩:=h
 refine⟨F,d,p,?_⟩
 rw[kRd,hy]
 exact le_trans (by norm_num[hXd]) (dFI.avN p hf)
theorem vb5(h:a6J P)(hy:Q.Y=weak hEb.m):
  hEb.lens.h4A Q P:=by
 obtain⟨F,d,p,hf⟩:=h
 refine⟨F,d,p,?_⟩
 rw[kRd,hy]
 exact dFI.regular p hf
theorem vb3(p:baC P F d)(hy:1≤bbi F)(hx:5≤bbh F)
  (hb:1≤bbg F)(hq:Q.Y=weak hEb.m):
  hEb.lens.h4A Q P:=by
 refine⟨F,d,p,?_⟩
 rw[kRd,hq]
 exact dFI.low p hy hx hb
end ahk.Geo.hXb
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open ahk.Dual a9c
open scoped Classical
/-- In a front row, the small-count option uses h and the other option uses H.
    The projected value h is available in both cases. -/
def idn(p:f8P)(r:Entry):Prop:=
  ∀j≤p.ag9.n,r.t≤val (p.ag9.tick j) →
   let z:=p.ag9.row j
   r.sG≤val z.G ∧
   r.sH≤val (if r.family= .front∧r.N≤val 668300000 then z.h else z.H) ∧
   r.sJ≤val z.J∧r.g≤val z.g∧r.h≤val z.h∧r.H≤val z.C∧r.J≤val z.C
theorem idm.idu{p:f8P}{r:Entry}(c:idm p r)(h:r.family≠ .front):
  idn p r:=by
 intro j hj ht
 simpa[h] using c j hj ht
end ahk.Certificate.a9e.Section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual ahk.Certificate ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open scoped Classical
variable{M C G f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{i j:ahk.Certificate.a9e.Bin}{p:f8P}
variable{a b:ahk.Certificate.Interval.gio E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{row:Ideal R→Entry}{ax:Ideal R→Bool}
theorem Register.idr{d8m:List ahk.Certificate.a9e.Bin}
  (reg:Register N C E i I ax row)(hp:P∈I)(hn:P≠ ⊥)
  (s:idp N G C E L f d8m i j)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (inv:Lens.ido a.g I id (fun J=>(row J).N))
  (hy:a.h.Y=hXb.weak hHf.m)(fh:a.h.f=303/10000)
  (hv:hXb.a6J P)(hd:(row P).N≤val 668300000∨hXb.h4n P)
  (o:Section.hEH p (row P))
  (sH:hXb.h4n P→hHf.lens.hHW b.h {P} id (fun J=>(row J).H))
  (wH:hHf.lens.hHW a.h {P} id (fun J=>(row J).H)):
  Section.idn p (Section.hEJ (row P) .front):=by
 have nn:0≤(row P).H:=by
  rw[reg.first P hp hn]
  exact hHf.hF7 s.hFy.scale.aaS (reg.parent P hp hn)
 have cost:303/10000*(row P).H≤(row P).N:=by
  have hi:=o.2.2.1
  norm_num[Dual.val,Dual.unit,rat] at hi
  linarith only[nn,hi]
 have single:=reg.single hp
 have sub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 have hz {F:aeH} (hl:F.L=a.g.L) (ha:F.A=a.g.A):
   Lens.ido F {P} id (fun J=>(row J).N):=by
  intro U hu hq hsmall ad3 J hJ hmem
  rw[ha]
  rw[hl] at ad3
  exact inv U hu hq hsmall ad3 J (hJ.trans sub) hmem
 have sho:=s.hFy
 have outerH:=reg.outer sho s.hFQ.valid hHf Entry.H sho.left reg.first
  (fun J hJ he=>(reg.idle J hJ he).2.1)
 have outerJ:=reg.outer sho s.hFQ.valid idy Entry.J sho.right reg.second
  (fun J hJ he=>(reg.idle J hJ he).2.2)
 intro j hj ht
 change (row P).t≤value (p.ag9.tick j) at ht
 have hH:(row P).H≤value (p.ag9.row j).C:=idz (hc.outer hx outerH j hj) hp ht
 have hJ:(row P).J≤value (p.ag9.row j).C:=idz (hc.outer hx outerJ j hj) hp ht
 have hH':=hH.trans_eq (one_mul _).symm
 have aMV:P∈({P}:Finset (Ideal R)):=mem_singleton_self _
 have hsoft:(row P).H≤value (p.ag9.row j).h:=by
  have src:=single.anE sho (Lens.idw hHf) a.hm a.hc
   (hz (F:=a.h) (a.aEO.trans rfl) (a.aas.trans rfl)) Entry.H wH (by
    intro J hJ _
    have eJ:J=P:=mem_singleton.mp hJ
    subst J
    refine⟨hn,reg.first _ hp hn,hXb.h4E hv hy,?_⟩
    rw[fh];exact cost)
  exact idl.single (p:=p.ag9) (j:=j) hc.abu hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
 refine⟨gcn _,?_,gcn _,gcn _,hsoft,hH,hJ⟩
 by_cases hn':(row P).N≤val 668300000
 · rw[if_pos (show(Section.hEJ (row P) .front).family= .front ∧
      (Section.hEJ (row P) .front).N≤val 668300000 from ⟨rfl,hn'⟩)]
   exact hsoft
 rw[if_neg (show ¬((Section.hEJ (row P) .front).family= .front ∧
     (Section.hEJ (row P) .front).N≤val 668300000) from fun h=>hn' h.2)]
 have hhard:=hd.resolve_left hn'
 have src:=single.anE sho (Lens.idw hHf) b.hm b.hc
  (hz (F:=b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.H (sH hhard) (by
   intro J hJ _
   have eJ:J=P:=mem_singleton.mp hJ
   subst J
   refine⟨hn,reg.first _ hp hn,hXb.h4D hhard hc.gXm,?_⟩
   rw[hc.fh];exact cost)
 exact idl.single (p:=p.ag9) (j:=j) hc.avN hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
end ahk.Geo
end
end
section
variable[iρ:bpB]
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{C G:ℕ}{E z s δ b Q:ℚ}{N:Net Ω (Fin 5)}
local notation "unitC" => baw.avW.factor
namespace Lens
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{x:ℚ}{j₀:ℕ}
open a6D.Sections (rpQ dG9 prev_le dG8 rpK rqD rqC rqE)
local notation "CapA" => baw.avW.baD.hHK
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
private theorem vbo
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=adu o CapA)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  vbq U₁≤vbq U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,rqp o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=dG9 (p.d3a.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change vbq U₁≤vbq U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[vbq,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
theorem vbn(hco:l₀.vbl)
  (hbox:N.V j₀≤ba8 slots Ω 88021 28892 CapA)
  (hrank:x≤vbq (N.V j₀))
  (targets:Finset (Ideal R))(hp:∀i∈targets,i.IsPrime):
  ∃L:ℕ→ℚ,L 0=x∧L 672=0∧ ∀k<672,
   L k≤L (k+1)∨ ∃(g:R) (V:System) (d:ℕ→ℕ),
   L k≤L (k+1)+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1) ∧
   fyv l₀.u l₀.lim (fyZ Fν l₀.π V) (l₀.n+2) (vbq V) d ∧
   g≠0∧V=aqm (N.V j₀) g∧(∀i∈targets,g∉i) ∧
   (∀f∈enlarge (fyZ Fν l₀.π V),
    (wt (fsQ l₀.u) f:ℚ)≤(1-(k:ℚ)/672)*88024 ∧
    (wt (fsP l₀.u) f:ℚ)≤(1-(k:ℚ)/672)*28896 ∧
    ∀i,(wt (fsT l₀.u i) f:ℚ)≤(1-(k:ℚ)/672)*((l₀.lim i:ℚ)+1)):=by
 obtain⟨o,hA,hlim⟩:=hco
 have hhlim:=bpB.vbp
 let r:τ→ℕ:=fun x=>Sum.elim (fun i:Fin 3=> ![88,43,0] i)
  (fun j=>bpB.mult (CapA (o (.inl j))+1)) (l₀.u.symm x)
 have rx (i:Fin 3):r (rqG l₀.u i)= ![88,43,0] i:=by simp[r,rqG]
 have rs (i:ι):r (rqv l₀.u i) =
   bpB.mult (CapA (o (.inl i))+1):=by simp[r,rqv]
 obtain⟨s,j,c,pair,mults,hg,hout,weights⟩:=rpQ l₀.e r targets hp
 let g:R:= ∏i∈s,a6D.Sections.factor (l₀.e (.inl (j i))) (c i)
 have gj:wt (fsQ slots) g=131:=by
  unfold g
  rw[weights _ (bcs slots),rqD hA r,rx,rx,rx];rfl
 have gi:wt (fsP slots) g=43:=by
  unfold g
  rw[weights _ (bcr slots),rqC hA r,rx,rx];rfl
 have gs (i:ι):wt (fsT slots (o (.inl i))) g =
   bpB.mult (CapA (o (.inl i))+1):=by
  unfold g
  rw[weights _ (fy8 slots _),rqE hA r i]
  exact rs i
 let V:=fun k:ℕ=>aqm (N.V j₀) (g^k)
 let L:=fun k:ℕ=>if k=0 then x else vbq (V k)
 refine⟨L,if_pos rfl,?_,?_⟩
 · have hzero:V 672= ⊥ := (hA.vbm hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
   change vbq (V 672)=0
   rw[hzero,vbq,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
 intro k hk
 by_cases h:L k≤L (k+1)
 · exact Or.inl h
 right
 have hL:L k≤vbq (V k):=by
  by_cases he:k=0
  · subst k
    have hz:V 0=N.V j₀:=by
     ext f
     change g^0*f∈N.V j₀↔f∈N.V j₀
     simp
    simpa only[L,if_pos rfl,hz] using hrank
  simp[L,he]
 have hN:L (k+1)=vbq (V (k+1)):=by simp[L]
 have hM:0<vbq (V k):=by
  apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
  rw[hN]
  unfold vbq
  exact div_nonneg (by positivity) (by positivity)
 obtain⟨hv,_,hfit⟩:=hA.vbm hhlim hg gj gi gs hbox hk.le
 letI:=(fyC slots Ω 88021 28892 CapA).2
 letI:Module.Finite Ω (V k):=Submodule.finiteDimensional_of_le hv
 let _:LinearOrder τ:=LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
 obtain⟨d,hd⟩:=hA.data MonomialOrder.lex l₀.card hv hM le_rfl
 have discountAB (a b:ℕ) (h₁:a*(88+43+0)≤b*88024)
   (h₂:a*(43+2*0)≤b*28896)
   (h₃:∀i,a*(bpB.mult (CapA (o (.inl i))+1))≤b*(CapA (o (.inl i))+1)):
   a*(l₀.n+1).factorial*finrank Ω (V k) ≤
    a*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
    b*(∏i,(gone o CapA i+1))*d (l₀.n+1):=by
  have hab:=a6D.Sections.balanced l₀.u (adu o CapA) s j
   (fun i=>algebraMap Ω Fν (c i)) (a:=a) (b:=b)
   (by rw[mults,mults,mults,rx,rx,rx];exact h₁)
   (by rw[mults,mults,rx,rx];exact h₂)
   (by intro i;rw[mults,rs];exact h₃ i)
  exact hA.rpW (n:=l₀.n+1) (a:=a) (b:=b)
   (V:=V k) (H:=fy4 l₀.u Fν (adu o CapA)) (d:=d)
   MonomialOrder.lex hv s j c l₀.card hd.d3a pair hab
 have dh:=discountAB 69200 103 (by decide) (by decide)
  (fun i=>(bpB.vbr (hhlim (o (.inl i)))).2.2)
 have hnext:aqm (V k) g=V (k+1):=by
  ext f
  change g^k*(g*f)∈N.V j₀↔g^(k+1)*f∈N.V j₀
  rw[pow_succ,mul_assoc]
 change 69200*(l₀.n+1).factorial*finrank Ω (V k) ≤
  69200*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
  103*(∏i,(gone o CapA i+1))*d (l₀.n+1) at dh
 rw[hnext] at dh
 have p:fyv l₀.u l₀.lim (fyZ Fν l₀.π (V k))
   (l₀.n+2) (vbq (V k)) d:=by rw[hlim];exact hd
 have step:=l₀.vbo o hlim p dh
 refine⟨g^k,V k,d,?_,p,pow_ne_zero k hg,rfl,?_,?_⟩
 · rw[hN]
   exact hL.trans step
 · exact fun i hi z=>hout i hi ((hp i hi).mem_of_pow_mem k z)
 rw[hlim]
 exact hfit
end Lens
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{C G:ℕ}{E z s δ b Q:ℚ}{N:Net Ω (Fin 5)}
local notation "unitC" => baw.avW.factor
local instance liveInf20:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{p:hGk}
local notation "ClkA" => baw.avW.baD.hHK
lemma hGk.rSz.axa(d:p.rSz N C z s δ b)
  (hQ:Q≤d.aKV){j:ℕ}{level x:ℚ}
  (hbox:N.V j≤ba8 slots Ω 88021 28892 ClkA)
  (hrank:x≤Lens.vbq (N.V j))
  (hj:j≤N.T)(he:(j:ℚ)/unitC C=level)(hu:z<level):
  hJz x (level-z) s δ b Q:=by
 let targets:=d.U.image (fun i=>(p.image (d.M i)).comap p.π)
 have hprime:∀J∈targets,J.IsPrime:=by
  intro J hJ
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hJ
  exact(d.site i hi level).prime.comap _
 obtain⟨L,h₀,h₁,hst⟩:=p.lens.vbn ⟨p.o,p.h,rfl⟩ (N:=N) (j₀:=j)
  hbox hrank targets hprime
 refine⟨L,h₀,h₁,fun k hk=> ?_⟩
 rcases hst k hk with drop|⟨g,V,a,hl,ha,hg,hsub,hout,hfit⟩
 · exact .inl drop
 refine .inr ⟨ratio a 1,ratio a 2,ratio a 3,?_,?_⟩
 · change L k≤L (k+1)+((4:ℕ):ℚ)*(103/69200)*ratio a 3 at hl
   simpa only[Nat.cast_ofNat] using hl
 have hc:fyv fyS (adu p.o ClkA)
   (fyZ (Generic 1) p.π V) 4 (Lens.vbq V) a:=ha
 have hh:hJC (level-z) s δ b d.aKV (1-(k:ℚ)/672)
   (ratio a 1) (ratio a 2) (ratio a 3):=by
  refine d.hE4.tS4 (L:=fun i=>p.image (d.M i))
   (q:=d.q) (k:=d.k) (ℓ:=d.ℓ) hj hc he hu d.gap d.pos d.wide d.base
   d.anti ?_ d.small d.nonneg d.fsB hg hsub.le ?_ ?_ ?_ hfit
  · intro i hi
    rw[hc.volume]
    exact d.site i hi _
  · intro i hi
    exact hout _ (Finset.mem_image_of_mem _ hi)
  · have hkk:(k:ℚ)<672:=by exact_mod_cast hk
    linarith only[hkk]
  · exact sub_le_self _ (by positivity)
 obtain⟨hx,hy,hz,hzy,hu₀,hu₁,hpos⟩:=hh
 have hs:=d.gap
 have hp:=d.pos
 have ht:=sub_pos.mpr hu
 refine⟨hx,hy,hz,hzy,hu₀,hu₁,le_trans ?_ hpos⟩
 gcongr
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Certificate.a9e ahk.Dual
open ahk.Certificate (rat)
open scoped Classical
local notation "unitC" => baw.avW.factor
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:aeP (value M)}
variable{z s:ℚ}{ayn:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{ajC:ℕ→ℕ→ Prop}
variable{F:aeH}
namespace kRT
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{l₀:Lens τ ι ν}
theorem anE(reg:kRT N C E i ayn b r)(ss:hEY N G C E rows)
  (thin:l₀.ap0)(minY:l₀.coeff*3≤F.Y)(hc:l₀.Compatible F E)
  (hz:Lens.ido F ayn id (fun P=>(r P).N))
  (w:Entry→ℚ)
  (reb:l₀.vbf F ayn id (fun P=>w (r P)))
  (ha:∀P∈ayn,w (r P)≠0→ P≠ ⊥ ∧ w (r P)=l₀.aav E (b P) P ∧
   l₀.h4A F P∧F.f*w (r P)≤(r P).N):
  l₀.vce N C F rows ayn (fun P=>w (r P)) (fun P=>(r P).t) (fun P=>(r P).N):=by
 apply l₀.vbS (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.box _ _ _ _ _ hz reb
 · intro P hp
   by_cases hw:w (r P)=0
   · exact hw.ge
   obtain⟨hn,he,_⟩:=ha P hp hw
   rw[he]
   exact l₀.nn ss.scale.aaS (reg.parent P hp hn)
 · intro P hp
   exact(Dual.gcn _).trans (reg.time P hp)
 · intro P hp
   by_cases hw:w (r P)=0
   · rw[hw,mul_zero]
     exact reg.afs P hp
   exact(ha P hp hw).2.2.2
 · exact fun _ _ _ _ _ _ h=>h
 intro P hp hw
 obtain⟨hn,he,hs,_⟩:=ha P hp hw
 exact⟨reg.parent P hp hn,he,hs,(reg.start P hp hn).1⟩
end kRT
end ahk.Geo
end
end
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
local instance tightBothInf20:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{F:aeH}
theorem hEY.reC(ss:hEY N G C E tab):
  ∀i<tab.n,0<tab.R i→ ∃j:ℕ,j≤N.T∧(j:ℚ)/unitC C=tab.level i ∧
   tab.R i≤Lens.vbq (N.V j):=by
 intro i hi hR
 obtain⟨j,he,hr⟩:=ss.raw i hi
 obtain⟨k,d,hk,hk',_⟩:=ss.base.axa i hi hR
 have heq:=he.trans hk'.symm
 rw[div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
 have hjk:j=k:=Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
 exact⟨j,hjk.symm ▸ hk,he,hr⟩
variable{δ:ℚ}
theorem hEY.nh8(ss:hEY N G C E tab)
  (h:nhZ N C tab z s δ b Q)(hQ:0<Q)
  (i:ℕ)(hi:i<tab.n)(hR:0<tab.R i)(hu:z<tab.level i):
  hJz (tab.R i) (tab.level i-z) s δ b Q:=by
 obtain⟨j,hj,he,hrank⟩:=ss.reC i hi hR
 rcases h with h|h
 · obtain⟨d,hpay⟩:=h.real hQ
   exact d.axa hpay (ss.box j) hrank hj he hu
 obtain⟨d,hpay⟩:=h.real hQ
 exact d.axa hpay (ss.box j) hrank hj he hu
theorem hEY.idA(ss:hEY N G C E tab)
  (hp:nhZ N C tab z s c b Q)
  (h:hEb.lens.vce N C F tab I w t n):
  F.kC6 (hEb.lens.ahw F) 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_,h.reT
  ⟨fy3,fyx,rfl⟩ ss.box ss.reC,ss.nh8 hp,by intro hmode;contradiction⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,hj,he,u⟩:=ss.left.axa i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.auP u.four,
    h.axa J hJ hpos i hi hR j d hj he u⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reQ hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace baw.baA
open Finset MvPolynomial Module a6D.Sections
open scoped Classical
variable{K σ:Type} [Field K]{U V:Submodule K (MvPolynomial σ K)}
private theorem vc1(W:Submodule K (MvPolynomial σ K))[Module.Finite K W]
  (f:MvPolynomial σ K →ₗ[K] MvPolynomial σ K):
  finrank K (W.map f)+finrank K (W⊓LinearMap.ker f:Submodule K (MvPolynomial σ K)) =
   finrank K W:=by
 have h:=(f.domRestrict W).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,(W.equivSubtypeMap _).finrank_eq] at h
 have he:(LinearMap.ker (f.domRestrict W)).map W.subtype=W⊓LinearMap.ker f:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact⟨y.property,hy⟩
  · rintro ⟨h₁,h₂⟩
    exact⟨⟨x,h₁⟩,h₂,rfl⟩
 rwa[he] at h
private theorem vc0{W:Submodule K (MvPolynomial σ K)} [Module.Finite K W]
  (x:σ)(c:K)(hU:U≤W)(hV:V≤W)(hm:∀p∈U,MvPolynomial.X x*p∈W):
  finrank K U+finrank K (V.map (axis x c).toLinearMap)≤finrank K W:=by
 let g:=factor x c
 let φ:=(axis x c).toLinearMap
 have hmul:U.map (LinearMap.mulLeft K g)≤W⊓LinearMap.ker φ:=by
  rintro _ ⟨p,hp,rfl⟩
  constructor
  · change (MvPolynomial.X x-C c)*p∈W
    rw[sub_mul,C_mul']
    exact W.sub_mem (hm p hp) (W.smul_mem c (hU hp))
  · change axis x c (factor x c*p)=0
    rw[_root_.map_mul,tSP,zero_mul]
 have hinj:Function.Injective (LinearMap.mulLeft K g):=fun _ _ h=>
  mul_left_cancel₀ (lMU x c) h
 have hr:=(U.equivMapOfInjective (LinearMap.mulLeft K g) hinj).finrank_eq
 have hm':=Submodule.finrank_mono hmul
 have hv':=Submodule.finrank_mono (Submodule.map_mono (f:=φ) hV)
 have hc:=vc1 W φ
 change finrank K U+finrank K (V.map φ)≤finrank K W
 omega
variable{e:(Fin 3 ⊕ Fin 2) ≃ σ}{D w:ℕ}{A:Fin 2→ℕ}
private theorem vcZ(e:(Fin 3 ⊕ Fin 2) ≃ σ)(j:Fin 2):
  (MvPolynomial.X (rqv e j):MvPolynomial σ K) ∈
   ba8 e K 0 0 (fun i=>if i=j then 1 else 0):=by
 apply(monomial_mem_restrictSupport K).mpr
 left
 fin_cases j<;>simp[box,rqG,rqv,Finsupp.single_apply]
private theorem vcX[Module.Finite K V](hV:V≤ba8 e K D w A)
  (j:Fin 2)(c:K)(n:ℕ):
  ∃W:Submodule K (MvPolynomial σ K),Module.Finite K W∧V≤W ∧
   W≤ba8 e K D w (fun i=>A i+if i=j then n else 0) ∧
   (∀p∈W,dIt e K p∈fyZ (Param K (Fin 2)) (dIt e K) V) ∧
   n*finrank K (V.map (axis (rqv e j) c).toLinearMap)≤finrank K W:=by
 induction n with
 | zero=>
  refine⟨V,inferInstance,le_rfl,?_,fun _ hp=>fyF _ _ hp,by simp⟩
  simpa using hV
 | succ n ih=>
  obtain⟨U,hf,hU,hu,hg,hr⟩:=ih
  letI:Module.Finite K U:=hf
  let x:=rqv e j
  let W:=U⊔U.map (LinearMap.mulLeft K (MvPolynomial.X x))
  letI:Module.Finite K W:=by unfold W;infer_instance
  have hu':U≤W:=le_sup_left
  refine⟨W,inferInstance,hU.trans hu',?_,?_,?_⟩
  · refine sup_le (hu.trans (hJf e le_rfl le_rfl ?_)) ?_
    · intro i
      split<;>omega
    rintro _ ⟨p,hp,rfl⟩
    apply hJf e (show 0+D≤D by omega) (show 0+w≤w by omega) _
     (tSW e (vcZ e j) (hu hp))
    intro i
    split<;>omega
  · intro p hp
    obtain⟨f,hf,g,⟨a,ha,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hp
    rw[_root_.map_add]
    apply Submodule.add_mem _ (hg _ hf)
    change dIt e K (swV e K j*a)∈_
    rw[_root_.map_mul,tTA,←Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hg _ ha)
  · rw[Nat.succ_mul]
    apply le_trans (Nat.add_le_add_right hr _)
    exact vc0 _ c hu' (hU.trans hu') (fun p hp=>
     (show U.map (LinearMap.mulLeft K (MvPolynomial.X x))≤W from le_sup_right) ⟨p,hp,rfl⟩)
end baw.baA
end
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW a6D.Sections Module
open scoped Classical
theorem vca{V:System} [Module.Finite Ω V]
  (hv:V≤ba8 slots Ω 88021 28892 baD.hHK)
  (j:Fin 2)(c:Ω):
  finrank Ω (V.map (axis (rqv slots j) c).toLinearMap) ≤
   (baD.hHK (1-j)+1) *
    finrank (Generic 2) (fyZ (Generic 2) (dIt slots Ω) V):=by
 apply sBX (c:=baD.hHK j+1)
 intro n
 obtain⟨W,hf,_,hw,hg,hr⟩:=vcX hv j c n
 letI:Module.Finite Ω W:=hf
 have hle:fyZ (Generic 2) (dIt slots Ω) W ≤
   fyZ (Generic 2) (dIt slots Ω) V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  exact hg p hp
 have h:=fyw.rank MonomialOrder.lex hw
 rw[Fin.prod_univ_two] at h
 have hp:(gone fy2 (fun i=>baD.hHK i+if i=j then n else 0) 0+1) *
   (gone fy2 (fun i=>baD.hHK i+if i=j then n else 0) 1+1) =
   (baD.hHK j+1+n)*(baD.hHK (1-j)+1):=by
  have ho (u:Fin 2):fy2 (.inr u)=u:=by fin_cases u<;>rfl
  fin_cases j<;>norm_num[gone,ho,baD.hHK]<;>ring
 rw[hp] at h
 rw[←Nat.mul_assoc (baD.hHK j+1+n)]
 exact hr.trans (h.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono hle)))
end ahk.Geo
end
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo.tS9
open baw baw.baA baw.avW abk.Geometry Finset Module a6D.Sections
open scoped Classical
local notation "A₀" => baw.avW.baD.hHK
local notation "P₂" => fyZ (Generic 2) (dIt slots Ω)
variable{ρ:Type*}{U V:System}{p:hGk}{r:ℚ}{d:ℕ→ℕ}
theorem vcW{a b:ℕ}
  (s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  (h₃:a*(88+43+0)≤b*88024)
  (h₄:a*(43+2*0)≤b*28896)
  [Module.Finite Ω U]
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d):
  2*(a*∑i∈jets s j,finrank (Generic 2)
   ((P₂ U).map (axis (jet (j i)) (algebraMap Ω (Generic 2) (c i))).toLinearMap)) ≤
  b*d 2:=by
 have hb:=balanced fzd (adu fy2 A₀) (jets s j)
  (fun i=>jet (j i)) (fun i=>algebraMap Ω (Generic 2) (c i)) (a:=a) (b:=b)
  (by rw[tTi,tTi,tTi,h₀,h₁,h₂];exact h₃)
  (by rw[tTi,tTi,h₁,h₂];exact h₄)
  (fun i=>Fin.elim0 i)
 exact tTd (jets s j) (fun i=>jet (j i))
  (fun i=>algebraMap Ω (Generic 2) (c i)) q.size (by decide) q.d3a hb
theorem vcY(p:hGk)(i:Fin 4)(hi:i≠rqv fyS 0)
  (c:Ω)(z f:R)(ht:fyu slots V f)[Module.Finite Ω V]
  (he:auB z V=U):
  finrank Ω (U.map (axis (p.e (.inl i)) c).toLinearMap) ≤
  gxn f*finrank (Generic 2)
   ((P₂ U).map (axis (jet i) (algebraMap Ω (Generic 2) c)).toLinearMap):=by
 have hr:=fyw.tTe MonomialOrder.lex ht.2 (jet i) c z
 have hm:p.e (.inl i)=slots (.inl (jet i)):=by
  change p.e (.inl i)=rqG slots (jet i)
  simpa only[tTf _ hi] using p.h.jet (jet i)
 rw[he,Fin.prod_univ_two] at hr
 rw[hm]
 exact hr
private theorem tTj{a b m z:ℕ}(hb:2*(69200*b)≤103*z)
  (hx:a≤ m*b):2*(69200*a)≤ m*(103*z):=by
 apply(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 69200 hx)).trans
 simpa only[mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left m hb
theorem vb6(p:hGk)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  [Module.Finite Ω U]
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (z f:R)(ht:fyu slots V f)[Module.Finite Ω V]
  (he:auB z V=U):
  2*(69200*∑i∈jets s j,
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap)) ≤
  gxn f*(103*d 2):=by
 have hb:=vcW (a:=69200) (b:=103) s j c h₀ h₁ h₂
  (by decide) (by decide) q
 have hx:=Finset.sum_le_sum (s:=jets s j)
  (fun i hi=>vcY p (j i) (Finset.mem_filter.mp hi).2 (c i) z f ht he)
 rw[←Finset.mul_sum] at hx
 exact tTj hb hx
end ahk.Geo.tS9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo.tS9
open baw baw.baA baw.avW abk.Geometry Finset Module a6D.Sections
open scoped Classical
local notation "A₀" => baw.avW.baD.hHK
local notation "P₂" => fyZ (Generic 2) (dIt slots Ω)
local notation "C₂" => (4000000*bpB.b)
variable{ρ:Type*}{U V:System}{p:hGk}{r:ℚ}{d:ℕ→ℕ}
theorem pwK(p:hGk)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (h₃:69200*multiplicity s j (rqv fyS 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤ba8 slots Ω 88021 28892 A₀):
  69200*∑i∈s.filter (fun i=>j i=rqv fyS 0),
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap) ≤
  103*C₂*finrank (Generic 2) (P₂ U):=by
 let t:=s.filter (fun i=>j i=rqv fyS 0)
 let u:=p.o (.inl 0)
 have h (i) (hi:i∈t):
   finrank Ω (U.map (axis (p.e (.inl (j i))) (c i)).toLinearMap) ≤
   (A₀ (1-u)+1)*finrank (Generic 2) (P₂ U):=by
  rw[(Finset.mem_filter.mp hi).2,p.h.seed]
  exact vca hv u (c i)
 have he (v:Fin 2):(A₀ v+1)*(A₀ (1-v)+1)=C₂:=by
  fin_cases v<;>norm_num[baw.avW.baD.hHK,bpB.b]<;>ring
 apply(Nat.mul_le_mul_left _ (Finset.sum_le_sum h)).trans
 rw[sum_const,smul_eq_mul,←mul_assoc]
 have hem:a6D.Sections.multiplicity s j (rqv fyS 0)=t.card:=by
  unfold a6D.Sections.multiplicity
  congr 1
  ext i;simp only[t,Finset.mem_filter]
 rw[hem] at h₃
 apply(Nat.mul_le_mul_right _ h₃).trans
 rw[←he u]
 simp only[u,mul_assoc,le_refl]
theorem vb8(p:hGk)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (hp:Set.InjOn (fun i=>(j i,c i)) ↑s)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  (h₃:69200*multiplicity s j (rqv fyS 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤ba8 slots Ω 88021 28892 A₀)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (z f:R)(ht:fyu slots V f)[Module.Finite Ω V]
  (he:auB z V=U):
  2*(69200*finrank Ω U)≤2*(69200*finrank Ω (aqm U
   (∏i∈s,a6D.Sections.factor (p.e (.inl (j i))) (c i)))) +
   gxn f*(103*d 2)+2*(103*C₂*finrank (Generic 2) (P₂ U)):=by
 have hp':Set.InjOn (fun i=>(p.e (.inl (j i)),c i)) ↑s:=by
  intro i hi l hl he
  apply hp hi hl
  simpa only[Prod.mk.injEq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] using he
 have hs:=tSV U s (fun i=>p.e (.inl (j i))) c hp'
 rw[←Finset.sum_filter_add_sum_filter_not s (fun i=>j i=rqv fyS 0)] at hs
 have hjet:=vb6 p s j c h₀ h₁ h₂ q z f ht he
 have hsd:=pwK p s j c h₃ hv
 apply(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 69200 hs)).trans
 rw[mul_add 69200,mul_add 69200,mul_add 2,mul_add 2,add_assoc,
  add_comm (gxn f*(103*d 2))]
 exact add_le_add (le_refl _) (add_le_add (Nat.mul_le_mul_left 2 hsd) hjet)
private theorem vb7{a a' w b c:ℕ}{u v:ℚ}
  (ha:2*(69200*a)≤2*(69200*a')+w*(103*b)+2*(103*C₂*c))
  (hb:(w:ℚ)≤u*C₂)
  (hc:6*(c:ℚ)/92151602049024≤v):
  6*(a:ℚ)/(92151602049024*C₂) ≤
  6*(a':ℚ)/(92151602049024*C₂) +
   103/69200*(3*u*((b:ℚ)/92151602049024)+v):=by
 have ha':=Nat.cast_le (α:=ℚ) |>.mpr ha
 push_cast at ha'
 have hpos:(0:ℚ)<(bpB.b:ℚ):=by exact_mod_cast (Nat.succ_pos bpB.tail)
 field_simp
 linarith only[mul_le_mul_of_nonneg_left hc hpos.le,ha',mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℚ) b),hc]
local instance:Infinite (Generic 2):=
 Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
theorem vb9{W:System}{w:ℕ}{u:ℚ}
  (hv:U≤ba8 slots Ω 88021 28892 A₀)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (hw:(w:ℚ)≤u*C₂)
  (ha:2*(69200*finrank Ω U)≤2*(69200*finrank Ω W) +
   w*(103*d 2)+2*(103*C₂*finrank (Generic 2) (P₂ U))):
  Lens.vbq U≤Lens.vbq W+103/69200*(3*u*ratio d 2+ratio d 3):=by
 have hm:6*(finrank (Generic 2) (P₂ U):ℚ)/92151602049024≤ratio d 3:=by
  simpa using q.aEI MonomialOrder.lex (fyw.fto hv)
 have h0:d 0=92151602049024:=by rw[q.volume];norm_num
 have hh:=vb7 ha hw hm
 have hv₂:ratio d 2=(d 2:ℚ)/92151602049024:=by rw[ratio,h0];norm_num
 rw[hv₂]
 norm_num[bpB.b,Lens.vbq,baw.avW.baD.hHK,Fin.prod_univ_two] at hh ⊢
 exact hh
variable{a:ℕ→ℕ}
theorem vcc(p:hGk)(hp:p=hEb∨p=hFU)
  {z f:R}(hz:z≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (he:auB z V=U)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (h:fyv fyS (adu p.o A₀)
   (fyZ (Generic 1) (dIt p.e Ω) U) 4 r a):
  4*ratio a 1-3*ratio d 1 =
   ((wt (fsT slots (p.o (.inl 0))) f:ℚ)+1)/((A₀ (p.o (.inl 0)):ℚ)+1):=by
 subst U
 rcases hp with rfl|rfl
 · change _=((wt (fsT slots 1) f:ℚ)+1)/(((bpB.tail:ℕ):ℚ)+1)
   rw[vbG hz hpr hf ht q h]<;>norm_num
 · change _=((wt (fsT slots 0) f:ℚ)+1)/(((3999999:ℕ):ℚ)+1)
   rw[vbB hz hpr hf ht q h]<;>norm_num
theorem vcb(i:Fin 2){f:R}(hf:f∈V)
  (hv:V≤ba8 slots Ω 88021 28892 A₀):
  (gxn f:ℚ)≤((wt (fsT slots i) f:ℚ)+1)/((A₀ i:ℚ)+1)*C₂:=by
 have h:=((ba9 slots).mp (hv hf)).2.2
 have h₀:(wt (fsT slots 0) f:ℚ)≤3999999:=by
  exact_mod_cast (show wt (fsT slots 0) f≤3999999 from h 0)
 have h₁:(wt (fsT slots 1) f:ℚ)≤bpB.tail:=by
  exact_mod_cast (show wt (fsT slots 1) f≤bpB.tail from h 1)
 rw[gxn,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
 fin_cases i
 · change _≤((wt (fsT slots 0) f:ℚ)+1)/(((3999999:ℕ):ℚ)+1)*C₂
   norm_num[bpB.b]
   field_simp
   linarith only[h₀,h₁]
 · change _≤((wt (fsT slots 1) f:ℚ)+1)/(((bpB.tail:ℕ):ℚ)+1)*C₂
   norm_num[bpB.b]
   field_simp
   linarith only[h₀,h₁]
theorem vcd{k:ℕ}{g z f:R}(i:Fin 2)
  (hg:g≠0)(hx:A₀ i+1≤672*wt (fsT slots i) g)
  (hz:z≠0)(hf:f≠0)
  (hv:g^k*(z*f)∈ba8 slots Ω 88021 28892 A₀):
  ((wt (fsT slots i) f:ℚ)+1)/((A₀ i:ℚ)+1)≤1-(k:ℚ)/672:=by
 have hs:=((ba9 slots).mp hv).2.2 i
 have hm {u v:R} (hu:u≠0) (hv:v≠0):
   wt (fsT slots i) (u*v)=wt (fsT slots i) u+wt (fsT slots i) v:=
  bcA _ (fy8 slots i) hu hv
 rw[hm (pow_ne_zero k hg) (mul_ne_zero hz hf),hm hz hf,f2E (fy8 slots i) hg] at hs
 have h₁:(k:ℚ)*((A₀ i:ℚ)+1)≤k*(672*(wt (fsT slots i) g:ℚ)):=by
  exact_mod_cast Nat.mul_le_mul_left k hx
 have h₂:(k:ℚ)*(wt (fsT slots i) g:ℚ)+(wt (fsT slots i) f:ℚ)≤(A₀ i:ℚ):=by
  exact_mod_cast (show k*wt (fsT slots i) g+wt (fsT slots i) f≤A₀ i by omega)
 apply(div_le_iff₀ (by positivity:0<(A₀ i:ℚ)+1)).2
 linarith only[h₁,h₂]
set_option maxHeartbeats 3500000 in
theorem vbv(p:hGk)(hpp:p=hEb∨p=hFU)(s:Finset ρ)(j:ρ→Fin 4)(c:ρ→Ω)
  (hp:Set.InjOn (fun i=>(j i,c i)) ↑s)
  (h₀:multiplicity s j (rqG fyS 0)=88)
  (h₁:multiplicity s j (rqG fyS 1)=43)
  (h₂:multiplicity s j (rqG fyS 2)=0)
  (h₃:69200*multiplicity s j (rqv fyS 0) ≤
   103*(A₀ (p.o (.inl 0))+1))
  [Module.Finite Ω U](hv:U≤ba8 slots Ω 88021 28892 A₀)
  (q:fyv fzd (adu fy2 A₀) (P₂ U) 3 r d)
  (h:fyv fyS (adu p.o A₀)
   (fyZ (Generic 1) (dIt p.e Ω) U) 4 r a)
  (g:R)(hge:(∏i∈s,a6D.Sections.factor (p.e (.inl (j i))) (c i))=g)
  (hg:g≠0)(hx:A₀ (p.o (.inl 0))+1≤672*wt (fsT slots (p.o (.inl 0))) g)
  (k:ℕ)(hv':U≤aqm (ba8 slots Ω 88021 28892 A₀) (g^k)):
  0≤4*ratio a 1-3*ratio d 1 ∧
  4*ratio a 1-3*ratio d 1≤1-(k:ℚ)/672 ∧
  Lens.vbq U≤Lens.vbq (aqm U g) +
   103/69200*(3*(4*ratio a 1-3*ratio d 1)*ratio d 2+ratio d 3):=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 2) (dIt slots Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨z,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U z
 have hV:V≤ba8 slots Ω 88021 28892 baw.avW.baD.hHK:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 baw.avW.baD.hHK).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB z V=U:=fy1 U hdiv
 have hw:=vcc p hpp hc hpr hf ht he q h
 have hcut:=vb8 p s j c hp h₀ h₁ h₂ h₃ hv q z f ht he
 rw[hge] at hcut
 rw[hw]
 exact⟨by positivity,
  vcd (p.o (.inl 0)) hg hx hc ht.1 (hv' (show z*f∈U from hf)),
  vb9 hv q (vcb _ hf hV) hcut⟩
end ahk.Geo.tS9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{C G:ℕ}{E z s δ b Q:ℚ}{N:Net Ω (Fin 5)}
local notation "unitC" => baw.avW.factor
namespace Lens
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{x:ℚ}{j₀:ℕ}
open a6D.Sections (rpQ dG9 prev_le dG8 rpK rqD rqC rqE)
local notation "CapA" => baw.avW.baD.hHK
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
private theorem vbu
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=adu o CapA)
  (p:fyv l₀.u l₀.lim (fyZ Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  vbq U₁≤vbq U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,rqp o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=dG9 (p.d3a.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change vbq U₁≤vbq U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[vbq,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
local instance:Infinite (Generic 1):=
 Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance:Infinite (Generic 2):=
 Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{s₀ t a T:ℚ}
set_option maxHeartbeats 6600000 in
theorem vbt(p₀:hGk)(hpp:p₀=hEb∨p₀=hFU)
  (dc:p₀.rSz N C z s₀ δ b)
  (hQ:Q≤dc.aKV)
  (hbox:N.V j₀≤ba8 slots Ω 88021 28892 CapA)
  (hrank:x≤vbq (N.V j₀))
  (hj:j₀≤N.T)(hu:z<(j₀:ℚ)/unitC C)
  (mov:kRc.vbs N C j₀ t a T):
  hJ3 x (j₀/unitC C-z) s₀ δ b Q (j₀/unitC C) t a T:=by
 obtain⟨agI,hsites,hmove⟩:=mov
 let targets:=agI ∪ dc.U.image (fun i=>(p₀.image (dc.M i)).comap p₀.π)
 have hp:∀J∈targets,J.IsPrime:=by
  intro J hJ
  rcases Finset.mem_union.mp hJ with h|h
  · exact hsites J h
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  exact(dc.site i hi 0).prime.comap _
 have hA:=p₀.h
 let l₀:=p₀.lens
 have hlim:l₀.lim=adu p₀.o CapA:=rfl
 have hhlim:=bpB.vbp
 let r:Fin 4→ℕ:=fun x=>Sum.elim (fun i:Fin 3=> ![88,43,0] i)
  (fun j=>bpB.mult (CapA (p₀.o (.inl j))+1)) (fyS.symm x)
 have rx (i:Fin 3):r (rqG fyS i)= ![88,43,0] i:=by simp[r,rqG]
 have rs (i:Fin 1):r (rqv fyS i) =
   bpB.mult (CapA (p₀.o (.inl i))+1):=by simp[r,rqv]
 obtain⟨s,j,c,pair,mults,hg,hout,weights⟩:=rpQ p₀.e r targets hp
 let g:R:= ∏i∈s,a6D.Sections.factor (p₀.e (.inl (j i))) (c i)
 have gj:wt (fsQ slots) g=131:=by
  unfold g
  rw[weights _ (bcs slots),rqD hA r,rx,rx,rx];rfl
 have gi:wt (fsP slots) g=43:=by
  unfold g
  rw[weights _ (bcr slots),rqC hA r,rx,rx];rfl
 have gs (i:Fin 1):wt (fsT slots (p₀.o (.inl i))) g =
   bpB.mult (CapA (p₀.o (.inl i))+1):=by
  unfold g
  rw[weights _ (fy8 slots _),rqE hA r i]
  exact rs i
 let V:=fun k:ℕ=>aqm (N.V j₀) (g^k)
 let L:=fun k:ℕ=>if k=0 then x else vbq (V k)
 refine⟨L,if_pos rfl,?_,?_⟩
 · have hzero:V 672= ⊥ := (hA.vbm hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
   change vbq (V 672)=0
   rw[hzero,vbq,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
 intro k hk
 by_cases h:L k≤L (k+1)
 · exact Or.inl (sub_nonpos.mpr h)
 unfold hJ4
 right
 have hL:L k≤vbq (V k):=by
  by_cases he:k=0
  · subst k
    have hz:V 0=N.V j₀:=by
     ext f
     change g^0*f∈N.V j₀↔f∈N.V j₀
     simp
    simpa only[L,if_pos rfl,hz] using hrank
  simp[L,he]
 have hN:L (k+1)=vbq (V (k+1)):=by simp[L]
 have hM:0<vbq (V k):=by
  apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
  rw[hN]
  unfold vbq
  exact div_nonneg (by positivity) (by positivity)
 obtain⟨hv,_,hfit⟩:=hA.vbm hhlim hg gj gi gs hbox hk.le
 letI:=(fyC slots Ω 88021 28892 CapA).2
 letI:Module.Finite Ω (V k):=Submodule.finiteDimensional_of_le hv
 obtain⟨d,hd⟩:=hA.data MonomialOrder.lex (Fintype.card_fin 4) hv hM le_rfl
 have discountAB (a b:ℕ) (h₁:a*(88+43+0)≤b*88024)
   (h₂:a*(43+2*0)≤b*28896)
   (h₃:∀i,a*(bpB.mult (CapA (p₀.o (.inl i))+1))≤b*(CapA (p₀.o (.inl i))+1)):
   a*(l₀.n+1).factorial*finrank Ω (V k) ≤
    a*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
    b*(∏i,(gone p₀.o CapA i+1))*d (l₀.n+1):=by
  have hab:=a6D.Sections.balanced fyS (adu p₀.o CapA) s j
   (fun i=>algebraMap Ω (Generic 1) (c i)) (a:=a) (b:=b)
   (by rw[mults,mults,mults,rx,rx,rx];exact h₁)
   (by rw[mults,mults,rx,rx];exact h₂)
   (by intro i;rw[mults,rs];exact h₃ i)
  exact hA.rpW (n:=l₀.n+1) (a:=a) (b:=b)
   (V:=V k) (H:=fy4 fyS (Generic 1) (adu p₀.o CapA)) (d:=d)
   MonomialOrder.lex hv s j c l₀.card hd.d3a pair hab
 have dh:=discountAB 69200 103 Dp Dp
  (fun i=>(bpB.vbr (hhlim (p₀.o (.inl i)))).2.2)
 have hnext:aqm (V k) g=V (k+1):=by
  ext f
  change g^k*(g*f)∈N.V j₀↔g^(k+1)*f∈N.V j₀
  rw[pow_succ,mul_assoc]
 change 69200*(l₀.n+1).factorial*finrank Ω (V k) ≤
  69200*(l₀.n+1).factorial*finrank Ω (aqm (V k) g) +
  103*(∏i,(gone p₀.o CapA i+1))*d (l₀.n+1) at dh
 rw[hnext] at dh
 have p:fyv fyS l₀.lim (fyZ (Generic 1) l₀.π (V k))
   (l₀.n+2) (vbq (V k)) d:=by rw[hlim];exact hd
 have step:=l₀.vbu p₀.o hlim p dh
 obtain⟨d₃,p₃⟩:=fyw.data MonomialOrder.lex (Fintype.card_fin 3) hv hM le_rfl
 have hpw (i:Ideal R) (hi:i∈targets):g^k∉i:=
  fun z=>hout i hi ((hp i hi).mem_of_pow_mem k z)
 have hkk:(k:ℚ)<672:=by exact_mod_cast hk
 have hr₀:0≤1-(k:ℚ)/672:=by linarith only[hkk]
 have hfit₃:=(fyw.vbm hhlim hg gj gi (fun i=>Fin.elim0 i) hbox hk.le).2.2
 obtain⟨hs₁,hs₂⟩:=hmove hM hr₀ (pow_ne_zero k hg) le_rfl hv
  (fun i hi=>hpw i (Finset.mem_union_left _ hi)) p₃ hfit₃
 have hx:CapA (p₀.o (.inl 0))+1≤672*wt (fsT slots (p₀.o (.inl 0))) g:=by
  rw[gs 0]
  exact(bpB.vbr (hhlim (p₀.o (.inl 0)))).2.1
 have h₃:69200*a6D.Sections.multiplicity s j (rqv fyS 0) ≤
   103*(CapA (p₀.o (.inl 0))+1):=by
  rw[mults,rs 0]
  exact(bpB.vbr (hhlim (p₀.o (.inl 0)))).2.2
 obtain⟨he₀,he₁,he₂⟩:=tS9.vbv p₀ hpp s j c pair
  (by rw[mults];exact rx 0)
  (by rw[mults];exact rx 1)
  (by rw[mults];exact rx 2)
  h₃ hv p₃ p g rfl hg hx k
  (by intro f hf;exact hbox (show g^k*f∈N.V j₀ from hf))
 rw[hnext] at he₂
 have cl:hJC (j₀/unitC C-z) s₀ δ b Q (1-(k:ℚ)/672)
   (ratio d 1) (ratio d 2) (ratio d 3):=by
  have hh:hJC (j₀/unitC C-z) s₀ δ b dc.aKV (1-(k:ℚ)/672)
    (ratio d 1) (ratio d 2) (ratio d 3):=by
   refine dc.hE4.tS4 (L:=fun i=>p₀.image (dc.M i))
    (q:=dc.q) (k:=dc.k) (ℓ:=dc.ℓ) hj hd rfl hu dc.gap dc.pos dc.wide dc.base
    dc.anti ?_ dc.small dc.nonneg dc.fsB (pow_ne_zero k hg) le_rfl ?_ hr₀ ?_ hfit
   · intro i hi
     rw[hd.volume]
     exact dc.site i hi _
   · intro i hi
     exact hpw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
   · exact sub_le_self _ (by positivity)
  obtain⟨hx,hy,hz,hzy,hu₀,hu₁,hpos⟩:=hh
  have hs:=dc.gap
  have hp:=dc.pos
  have ht:=sub_pos.mpr hu
  refine⟨hx,hy,hz,hzy,hu₀,hu₁,le_trans ?_ hpos⟩
  gcongr
 have hpd (i:ℕ) (hi:i≤3):0<ratio d₃ i:=by
  unfold ratio
  exact div_pos (Nat.cast_pos.mpr (p₃.d3a.positive i hi))
   (Nat.cast_pos.mpr (p₃.d3a.positive 0 Dp))
 refine⟨ratio d 1,ratio d 2,ratio d 3,ratio d₃ 1,ratio d₃ 2,ratio d₃ 3,
  cl,hpd 1 Dp,hs₁,hpd 2 Dp,p₃.three.hodge₁,(hpd 3 Dp).le,
  p₃.kCz 1 Dp,he₀,he₁,?_,?_,hs₂⟩
 · rw[hN]
   apply sub_le_iff_le_add'.mpr
   exact hL.trans step
 · rw[hN]
   exact sub_le_iff_le_add'.mpr (hL.trans he₂)
end Lens
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
local instance twoPanelsInf20:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{F:aeH}
theorem hEY.rez(ss:hEY N G C E tab)
  (hp:nhZ N C tab z s c b Q)
  (h:kRc.vce N C F tab I w t n)
  {W a T:ℚ}{J:Finset κ}
  (rate:kC5 F (kRc.ahw F) W a T)
  (hJ:J⊆I)(hw:W≤ ∑i∈J,w i)(hQ:0<Q)
  (i:ℕ)(hi:i<tab.n)(hR:0<tab.R i)(hu:z<tab.level i):
  hJ3 (tab.R i) (tab.level i-z) s c b Q (tab.level i) (mean J w t) a T:=by
 obtain⟨j,hj,he,hrank⟩:=ss.reC i hi hR
 have mov:=h.witness rate hJ hw j hj
 rw[←he] at hu ⊢
 rcases hp with hp|hp
 · obtain⟨d,hpay⟩:=hp.real hQ
   exact Lens.vbt hEb (.inl rfl) d hpay (ss.box j) hrank hj hu mov
 obtain⟨d,hpay⟩:=hp.real hQ
 exact Lens.vbt hFU (.inr rfl) d hpay (ss.box j) hrank hj hu mov
theorem hEY.nVh(ss:hEY N G C E tab)
  (hp:nhZ N C tab z s c b Q)
  (h:kRc.vce N C F tab I w t n):
  F.kC6 (kRc.ahw F) 3 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_,h.reT
  ⟨fy2,fyw,rfl⟩ ss.box ss.reC,ss.nh8 hp,?_⟩
 swap
 · intro _ W a T J rate hJ hw hQ i hi hR hu
   exact ss.rez hp h rate hJ hw hQ i hi hR hu
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAJ hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reR hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
theorem hEY.srG(ss:hEY N G C E tab)
  (hp:nhZ N C tab z s c b Q)
  (h:hFU.lens.vce N C F tab I w t n):
  F.kC6 (hFU.lens.ahw F) 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_,h.reT
  ⟨fAD,fAC,rfl⟩ ss.box ss.reC,ss.nh8 hp,by intro hmode;contradiction⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAF hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,hj,he,u⟩:=ss.right.axa i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.auP u.four,
    h.axa J hJ hpos i hi hR j d hj he u⟩
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual ahk.Certificate ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open scoped Classical
variable{M C G f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{i j:ahk.Certificate.a9e.Bin}{p:f8P}
variable{a b:ahk.Certificate.Interval.gio E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{row:Ideal R→Entry}{ax:Ideal R→Bool}
theorem kRT.idr{d8m:List ahk.Certificate.a9e.Bin}
  (reg:kRT N C E i I ax row)(hp:P∈I)(hn:P≠ ⊥)
  (s:hD7 N G C E L f d8m i j)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (inv:Lens.ido a.g I id (fun J=>(row J).N))
  (hy:a.h.Y=hXb.weak hEb.m)(fh:a.h.f=303/10000)
  (hv:hXb.a6J P)(hd:(row P).N≤val 668300000∨hXb.h4n P)
  (o:Section.hEH p (row P))
  (sH:hXb.h4n P→hEb.lens.vbf b.h {P} id (fun J=>(row J).H))
  (wH:hEb.lens.vbf a.h {P} id (fun J=>(row J).H)):
  Section.idn p (Section.hEJ (row P) .front):=by
 have nn:0≤(row P).H:=by
  rw[reg.first P hp hn]
  exact hEb.hF7 s.hFy.scale.aaS (reg.parent P hp hn)
 have cost:303/10000*(row P).H≤(row P).N:=by
  have hi:=o.2.2.1
  norm_num[Dual.val,Dual.unit,rat] at hi
  linarith only[nn,hi]
 have single:=reg.single hp
 have sub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 have hz {F:aeH} (hl:F.L=a.g.L) (ha:F.A=a.g.A):
   Lens.ido F {P} id (fun J=>(row J).N):=by
  intro U hu hq hsmall ad3 J hJ hmem
  rw[ha]
  rw[hl] at ad3
  exact inv U hu hq hsmall ad3 J (hJ.trans sub) hmem
 have sho:=s.hFy
 have outerH:=reg.outer sho s.hFQ.valid hEb Entry.H sho.left reg.first
  (fun J hJ he=>(reg.idle J hJ he).2.1)
 have outerJ:=reg.outer sho s.hFQ.valid hFU Entry.J sho.right reg.second
  (fun J hJ he=>(reg.idle J hJ he).2.2)
 intro j hj ht
 change (row P).t≤value (p.ag9.tick j) at ht
 have hH:(row P).H≤value (p.ag9.row j).C:=idz (hc.outer hx outerH j hj) hp ht
 have hJ:(row P).J≤value (p.ag9.row j).C:=idz (hc.outer hx outerJ j hj) hp ht
 have hH':=hH.trans_eq (one_mul _).symm
 have aMV:P∈({P}:Finset (Ideal R)):=mem_singleton_self _
 have hsoft:(row P).H≤value (p.ag9.row j).h:=by
  have src:=single.anE sho (Lens.vbk hEb) a.hm ⟨a.hc.size,a.hc.agl,a.hc.volume,a.hc.threshold,a.hc.kRm⟩
   (hz (F:=a.h) (a.aEO.trans rfl) (a.aas.trans rfl)) Entry.H wH (by
    intro J hJ _
    have eJ:J=P:=mem_singleton.mp hJ
    subst J
    refine⟨hn,reg.first _ hp hn,hXb.vb5 hv hy,?_⟩
    rw[fh];exact cost)
  exact idl.single (p:=p.ag9) (j:=j) hc.abu hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
 refine⟨gcn _,?_,gcn _,gcn _,hsoft,hH,hJ⟩
 by_cases hn':(row P).N≤val 668300000
 · rw[if_pos (show(Section.hEJ (row P) .front).family= .front ∧
      (Section.hEJ (row P) .front).N≤val 668300000 from ⟨rfl,hn'⟩)]
   exact hsoft
 rw[if_neg (show ¬((Section.hEJ (row P) .front).family= .front ∧
     (Section.hEJ (row P) .front).N≤val 668300000) from fun h=>hn' h.2)]
 have hhard:=hd.resolve_left hn'
 have src:=single.anE sho (Lens.vbk hEb) b.hm ⟨b.hc.size,b.hc.agl,b.hc.volume,b.hc.threshold,b.hc.kRm⟩
  (hz (F:=b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.H (sH hhard) (by
   intro J hJ _
   have eJ:J=P:=mem_singleton.mp hJ
   subst J
   refine⟨hn,reg.first _ hp hn,hXb.vcV hhard hc.gXm,?_⟩
   rw[hc.fh];exact cost)
 exact idl.single (p:=p.ag9) (j:=j) hc.avN hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual (Family)
open scoped Classical
variable[iρ:bpB]{P:Ideal R}{F:R}
variable{E:ℚ}{D:Certificate.Interval.gio E}
/-- Use the actual second width in the weak projected price. -/
def vbh(D:Certificate.Interval.gio E):Prop:=
 D.g.Y= oaO∧D.h.Y=hXb.weak hEb.m
/-- Eligibility tests on actual near projections. -/
def kRa(v:Family)(P:Ideal R):Prop:=
 match v with
 | .full=>igA .full P
 | .weak=>m8z .weak P
 | .front=> ∃F d,baC P F d∧hXd≤hEb.rate F
 | .back=> ∃F d,baC P F d∧hXd≤hFU.rate F
 | .base=>True
theorem hGk.rTx(p:hGk)(ht:h4z≤ intrinsic F):hXd≤p.rate F:=by
 have he:hXd=3/4*h4z:=by norm_num[hXd,h4z]
 rw[he,hGk.rate]
 exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
theorem kRa.mWy{v:Family}(f:kRa v P)(b:vbh D):
  (v.gcl→kRc.h4A D.g P) ∧
  (v.gcm→hEb.lens.h4A D.h P):=by
 have ha:D.h.Y≤hXd:=b.2.le.trans hXb.dFI.abu
 cases v with
 | full=>
  change igA .full P at f
  rcases f with h|⟨F,d,q,h⟩
  · contradiction
  exact⟨fun _=>⟨F,d,q,b.1.le.trans (rTf.trans h)⟩,
   fun _=>⟨F,d,q,ha.trans (hEb.rTx h)⟩⟩
 | weak=>
  change m8z .weak P at f
  obtain⟨F,d,q,hy,hx,hb⟩:=f
  have h:oaO≤ intrinsic F:=by
   rw[q.hXe,oaO,Dual.V]
   have hu:(1:ℚ)≤bbi F:=by exact_mod_cast hy
   have hv:(5:ℚ)≤bbh F:=by exact_mod_cast hx
   linarith only[hu,hv]
  exact⟨fun _=>⟨F,d,q,b.1.le.trans h⟩,fun _=>hXb.vb3 q hy hx hb b.2⟩
 | front=>
  obtain⟨F,d,q,h⟩:=f
  exact⟨by simp[Family.gcl],fun _=>⟨F,d,q,ha.trans h⟩⟩
 | back | base=>simp[Family.gcm,Family.gcl]
theorem kRa.srw{v:Family}(hv:kRa v P)
  (g:D.g.Y=h4z)(h:D.h.Y=hXd):
  (v.gcc→kRc.h4A D.g P) ∧
  (v.gce→hEb.lens.h4A D.h P) ∧
  (v.gcf→hFU.lens.h4A D.h P):=by
 cases v with
 | full=>
  have f:igA .full P:=hv
  rcases f with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨fun _=>⟨F,d,q,g.le.trans ht⟩,
   fun _=>⟨F,d,q,h.le.trans (hEb.rTx ht)⟩,
   fun _=>⟨F,d,q,h.le.trans (hFU.rTx ht)⟩⟩
 | front=>
  obtain⟨F,d,q,ht⟩:=hv
  exact⟨by simp[Family.gcc],fun _=>⟨F,d,q,h.le.trans ht⟩,by simp[Family.gcf]⟩
 | back=>
  obtain⟨F,d,q,ht⟩:=hv
  exact⟨by simp[Family.gcc],by simp[Family.gce],fun _=>⟨F,d,q,h.le.trans ht⟩⟩
 | weak | base=>simp[Family.gcc,Family.gce,Family.gcf]
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Dual
open scoped Classical
def vbg{E:ℚ}(a b:Interval.gio E):Prop:=
 vbh a∧a.g.f=3/100∧a.h.f=303/10000∧b.g.Y=h4z∧b.h.Y=hXd ∧
  b.g.f=3/100∧b.h.f=303/10000∧b.g.A=a.g.A∧b.g.L=a.g.L
theorem d06.vbj{k M:ℕ}{E:ℚ}{a b:Interval.gio E}
  {i:Bin}{p:avX}{d:rcN}(r:d06 k M i p a b d)
  (hi:i.check=true)(hc:vbg a b)(hone:b.h.aaK=1000/1000):
  idq M i p a b (d.pRY.cap i):=by
 obtain⟨u,hu⟩:=r
 simp only[pRD.test,Bool.and_eq_true] at hu
 obtain⟨⟨⟨⟨⟨⟨hG,hH⟩,hg⟩,hh⟩,ho⟩,_⟩,_⟩:=hu
 obtain⟨_,_,_,yg,yh,fg,fh,ha,hl⟩:=hc
 exact⟨yg,yh,fg,fh,ha,hl,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic b.gv hG,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic b.hv hH,
  idl.reverse (nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic b.hv hH) hone,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic a.gv hg,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic a.hv hh,
  pRD.srq (a:=a) ho⟩
end ahk.Certificate.a9e.a9c
end
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual ahk.Certificate ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open scoped Classical
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{i j:ahk.Certificate.a9e.Bin}{p:f8P}{a b:ahk.Certificate.Interval.gio E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{row:Ideal R→Entry}{ax:Ideal R→Bool}
variable{v:Family}
theorem kRT.tick{d8m:List ahk.Certificate.a9e.Bin}(reg:kRT N C E i I ax row)(hp:P∈I)(hn:P≠ ⊥)
  (s:hD7 N G C E L f d8m i j)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (inv:Lens.ido a.g I id (fun J=>(row J).N))
  (hg:vbh a)(fg:a.g.f=3/100)(fh:a.h.f=303/10000)
  (hv:kRa v P)(o:Section.hEH p (row P))
  (low:(row P).G/2≤(row P).H)
  (sG:v.gcc→kRc.vbf b.g {P} id (fun J=>(row J).G))
  (sH:v= .full→hEb.lens.vbf b.h {P} id (fun J=>(row J).H))
  (wG:v.gcl→kRc.vbf a.g {P} id (fun J=>(row J).G) ∨
   ∀j≤p.ag9.n,2*(p.ag9.row j).C≤(p.ag9.row j).g)
  (wH:v.gcm→hEb.lens.vbf a.h {P} id (fun J=>(row J).H)):
  Section.idm p (Section.hEJ (row P) v):=by
 have nn:0≤(row P).H:=by
  rw[reg.first P hp hn]
  exact hEb.hF7 s.hFy.scale.aaS (reg.parent P hp hn)
 have cost:(3:ℚ)/100*(row P).G≤(row P).N ∧
   303/10000*(row P).H≤(row P).N∧303/10000*(row P).J≤(row P).N:=by
  have hi:=o.2.2.1
  have hj:=o.2.2.2
  norm_num[Dual.val,Dual.unit,rat] at hi hj
  exact⟨by linarith only[low,hi],by linarith only[nn,hi],hj.le⟩
 have single:=reg.single hp
 have sub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 have hz {F:aeH} (hl:F.L=a.g.L) (ha:F.A=a.g.A):
   Lens.ido F {P} id (fun J=>(row J).N):=by
  intro U hu hq hsmall ad3 J hJ hmem
  rw[ha]
  rw[hl] at ad3
  exact inv U hu hq hsmall ad3 J (hJ.trans sub) hmem
 have mv:=hv.mWy hg
 have sv:=hv.srw (D:=b) hc.srm hc.gXm
 have right:hFU.lens.Compatible (oAu b.h) E:=
  ⟨b.hc.size,b.hc.agl,b.hc.volume,b.hc.threshold,b.hc.kRm⟩
 have sho:=s.hFy
 have outerH:=reg.outer sho s.hFQ.valid hEb Entry.H sho.left reg.first
  (fun J hJ he=>(reg.idle J hJ he).2.1)
 have outerJ:=reg.outer sho s.hFQ.valid hFU Entry.J sho.right reg.second
  (fun J hJ he=>(reg.idle J hJ he).2.2)
 intro j hj ht
 change (row P).t≤value (p.ag9.tick j) at ht
 have hH:(row P).H≤value (p.ag9.row j).C:=idz (hc.outer hx outerH j hj) hp ht
 have hJ:(row P).J≤value (p.ag9.row j).C:=idz (hc.outer hx outerJ j hj) hp ht
 have hG:(row P).G≤(↑(2:ℕ):ℚ)*value (p.ag9.row j).C:=by
  norm_num;linarith only[low,hH]
 have hH':=hH.trans_eq (one_mul _).symm
 have hJ':=hJ.trans_eq (one_mul _).symm
 have aMV:P∈({P}:Finset (Ideal R)):=mem_singleton_self _
 refine⟨?_,?_,?_,?_,?_,hH,hJ⟩
 · change (if v.gcc then (row P).G else 0)≤_
   split
   · next hu=>
      have src:=single.anE sho Lens.vbi b.gm ⟨b.gc.size,b.gc.agl,b.gc.volume,b.gc.threshold,b.gc.kRm⟩
       (hz (F:=b.g) hc.limit hc.budget) Entry.G (sG hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
        rw[hc.fg];exact cost.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.full hx (sho.nVh s.hFQ.lower src) aMV hj ht hG
   exact gcn _
 · change (if v.gce then (row P).H else 0) ≤
    value (if v= .front then (p.ag9.row j).J else (p.ag9.row j).H)
   split
   · next hu=>
      by_cases hfull:v= .full
      · rw[if_neg (show v≠ .front by simp[hfull])]
        have src:=single.anE sho (Lens.vbk hEb) b.hm ⟨b.hc.size,b.hc.agl,b.hc.volume,b.hc.threshold,b.hc.kRm⟩
         (hz (F:=b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.H (sH hfull) (by
          intro J hJ _
          have eJ:J=P:=mem_singleton.mp hJ
          subst J
          refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
          rw[hc.fh];exact cost.2.1)
        exact idl.single (p:=p.ag9) (j:=j) hc.avN hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
      have hf:v= .front:=by
       cases v<;>simp[Family.gce] at hu hfull ⊢
      rw[if_pos hf]
      have cp:hEb.lens.Compatible (oAu b.h) E:=
       ⟨b.hc.size,b.hc.agl,b.hc.volume,b.hc.threshold,b.hc.kRm⟩
      have src:=single.anE (F:=oAu b.h) sho (Lens.vbk hEb) b.hm cp
       (hz (F:=oAu b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.H (hEb.lens.kRj (by norm_num[oAu])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
        simpa only[oAu,hc.fh] using cost.2.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.reverse hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
   exact gcn _
 · change (if v.gcf then (row P).J else 0)≤_
   split
   · next hu=>
      have src:=single.anE (F:=oAu b.h) sho (Lens.vbk hFU) b.hm right
       (hz (F:=oAu b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.J (hFU.lens.kRj (by norm_num[oAu])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
        simpa only[oAu,hc.fh] using cost.2.2)
      exact idl.single (p:=p.ag9) (j:=j) hc.reverse hx (sho.srG s.hFQ.lower src) aMV hj ht hJ'
   exact gcn _
 · change (if v.gcl then (row P).G else 0)≤_
   split
   · next hu=>
      by_cases safe:2*(p.ag9.row j).C≤(p.ag9.row j).g
      · have hl:=val_le.mpr safe
        rw[gcp] at hl
        exact hG.trans hl
      have fui:=(wG hu).resolve_right (fun h=>safe (h j hj))
      have src:=single.anE sho Lens.vbi a.gm ⟨a.gc.size,a.gc.agl,a.gc.volume,a.gc.threshold,a.gc.kRm⟩
       (hz (F:=a.g) rfl rfl) Entry.G fui (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
        rw[fg];exact cost.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.weak hx (sho.nVh s.hFQ.lower src) aMV hj ht hG
   exact gcn _
 · change (if v.gcm then (row P).H else 0)≤_
   split
   · next hu=>
      have src:=single.anE sho (Lens.vbk hEb) a.hm ⟨a.hc.size,a.hc.agl,a.hc.volume,a.hc.threshold,a.hc.kRm⟩
       (hz (F:=a.h) (a.aEO.trans rfl) (a.aas.trans rfl)) Entry.H (wH hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
        rw[fh];exact cost.2.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.abu hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
   exact gcn _
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:a5j}{w:K}
section
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{F:R}{Q:aeH}
private theorem h4v(hy:Q.Y=hXd)(hg:Q.aaK≤1026/1000)
  (h₂:degreeOf 2 F≠0)(hs:hHf.lens.h4x F/Q.Y<Q.aaK):
  wt (fsQ slots) F≤1∧wt (fsP slots) F=2∧wt (fsT slots 1) F≤1:=by
 have h:=(div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
 rw[hy] at h
 have hlow:3/4*intrinsic F+(wt (fsT slots 1) F:ℚ)*(88024/(4*343392)) ≤
   hHf.lens.h4x F:=by
  rw[hXb.h4o,hXb.rate,fy9]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hXb.a9j.aay.1 (Nat.cast_nonneg _))
 replace h:=hlow.trans_lt h
 norm_num[hXd] at h
 have ht:=(mul_le_mul_of_nonneg_left
  (show(1:ℚ)≤degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
  (show(0:ℚ)≤h4z by norm_num[h4z])).trans (h4s F)
 unfold h4z at ht
 have hb:(0:ℚ)≤wt (fsT slots 1) F:=Nat.cast_nonneg _
 have hx:=Lens.h4t h₂ (show intrinsic F<109/100*h4z by
  unfold h4z
  linarith only[hb,h])
 refine⟨hx,le_antisymm ?_ ?_, ?_⟩
 · apply Finset.sup_le
   intro d hd
   have hu:=(Finset.le_sup (f:=fsQ slots) hd).trans hx
   change d 0+d 1+d 2≤1 at hu
   change d 1+2*d 2≤2
   omega
 · have ha:=Nat.pos_of_ne_zero h₂
   obtain⟨d,hd,he⟩:=Finset.exists_mem_eq_sup F.support
    (show F.support.Nonempty from by
     by_contra hz
     rw[Finset.not_nonempty_iff_eq_empty] at hz
     simp[MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d=>d 2)
   rw[MvPolynomial.degreeOf_eq_sup,he] at ha
   refine le_trans ?_ (Finset.le_sup (f:=fsP slots) hd)
   change 2≤d 1+2*d 2
   omega
 · by_contra! hc
   have hf:(2:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast Nat.succ_le_of_lt hc
   linarith only[ht,hf,h]
private theorem h4w(p:Agreement g w Γ h)(hu:h≤1336)
  (hm:¬ Fixed F)(hf:baF F)
  (hx:wt (fsQ slots) F≤1)(hy:wt (fsP slots) F=2)
  (hb:wt (fsT slots 1) F≤1)(hsub:Δ⊆Γ)
  (hz:∀z∈Δ,MvPolynomial.aeval (point g w z) F=0):
  Δ.card≤1002000000000000:=by
 obtain⟨r,U,V,F₀,a,hc,hw,hd⟩:=p
 have ha:=((ba9 slots).mp hf).2.2 0
 have ha4:wt (fsT slots 0) F≤4000000:=ha.trans (by decide)
 have he:0<wt (fsT slots 0) F+2130706433*wt (fsT slots 1) F:=by
  rw[fy9,fy9]
  change 0<degreeOf 3 F+2130706433*degreeOf 4 F
  unfold ahk.Geo.Fixed at hm
  omega
 have hg:∀z∈Δ,(g z).natDegree≤132407:=by
  intro z h
  have:=hc.degree z (hsub h)
  omega
 have hs:=ahk.Geo.fsR Δ r g w F (wt (fsT slots 0) F)
  (wt (fsT slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
  (hc.inj.mono (show(Δ:Set K)⊆Γ from fun _ h=>hsub h))
  hg (fun z h=>by have:=hw z (hsub h);omega)
 omega
/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.h4u(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1336)
  (hy:Q.Y=hXd)(hg:Q.aaK≤1026/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (U:Finset (Ideal R))(hU:U⊆hFt N C i Δ cut)
  (cost:∀P∈U,303/10000*weights P≤(h4y N C i E Δ cut pick P).N):
  ∀F:R,Prime F→ ¬Fixed F→ baF F→degreeOf 2 F≠0 →
   Q.Y≤hHf.lens.h4x F →
   hHf.lens.h4x F/Q.Y<Q.aaK →
   hHf.lens.h4x F/Q.Y<hHf.lens.ahw Q →
   ∀I⊆U,(∀P∈I,F∈id P∧weights P≠0) →
   (∑P∈I,weights P)≤2*Q.E*Q.V*Q.Y^2:=by
 intro F _ hm hf h₂ _ hq _ I hI hi
 obtain⟨hx,ho,ht⟩:=h4v hy hg h₂ hq
 let map₀:=aSG N C i cut
 let B:=I.biUnion (fiber Δ map₀)
 have hb:B⊆Γ:=by
  intro x hx
  obtain⟨_,_,he⟩:=mem_biUnion.mp hx
  exact q.sub (hGb.mp he).1
 have hz:∀x∈B,MvPolynomial.aeval (point g w x) F=0:=by
  intro x hx
  obtain⟨P,hP,he⟩:=mem_biUnion.mp hx
  exact q.hGZ (P:=P) x he F (hi P hP).1
 have hsize:=h4w p hu hm hf hx ho ht hb hz
 have size:(∑P∈I,(h4y N C i E Δ cut pick P).N)≤(B.card:ℚ)/f8Q.scale:=by
  unfold B map₀
  rw[card_biUnion (h4p _ _ _),Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun _ _=>hGY _ _
 have lower:(303/10000:ℚ)*(∑P∈I,weights P)≤(B.card:ℚ)/f8Q.scale:=by
  rw[Finset.mul_sum]
  exact le_trans (sum_le_sum fun P hp=>cost P (hI hp)) size
 have upper:(B.card:ℚ)≤1002000000000000:=by exact_mod_cast hsize
 rw[hv,hy]
 unfold Dual.V hXd
 unfold f8Q.scale at lower
 linarith only[he,lower,upper]
end
section
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{P:Ideal R}{Q:aeH}
theorem Regular.h4q(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1336)
  (hy:Q.Y=hXd)(hg:Q.aaK≤1026/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (hp:P∈hFt N C i Δ cut)
  (cost:303/10000*weights P≤(h4y N C i E Δ cut pick P).N)
  (cls:hXb.h4n P):
  hHf.lens.hHW Q {P} id weights:=by
 intro F prime hm hb hlo hq hc I hI hi
 by_cases h₂:degreeOf 2 F=0
 · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
   · rw[h,sum_empty]
     have h₁:=zero_lt_one.trans Q.agl
     have h₂:=Q.volume
     positivity
   have ha':A=P:=mem_singleton.mp (hI ha)
   subst A
   have lower:=hXb.h4r cls prime.ne_zero (hi P ha).1 h₂
   exact(((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw[hy];exact lower)).elim
 exact q.h4u p hu hy hg he hv E pick weights {P}
  (singleton_subset_iff.mpr hp) (by intro P' hp';rw[Finset.mem_singleton] at hp';subst P';exact cost)
  F prime hm hb h₂ hlo hq hc I hI hi
end
end ahk.Certificate.a9e.Section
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
open ahk.Geo ahk.Geo.baE.gip
open scoped Classical
variable{N:Net Ω (Fin 5)}{C M G h k d:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
/-- A single fixed form can occur at several parents. Their assigned sets
    are disjoint, so the fixed-form estimate is paid only once. -/
theorem Regular.kRg(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(ht:264940000000000000=Γ.card)(hh:nku h)
  (choice:(h≤1396∧d=76142)∨(h≤1861∧d=77074)∨(h≤5588∧d=84528))
  (a:aeH)(hl:a.L≤11)(ha:nVi d≤a.A*f8Q.scale)
  (E:ℚ)(pick:Ideal R→Dual.Family):
  Lens.ido a (hFt N C i Δ cut) id (fun P=>(hFn N C i E Δ cut pick P).N):=by
 intro F hp hf _ hc U _ hu
 let map₀:=aSG N C i cut
 let B:=U.biUnion (fiber Δ map₀)
 have hb:B⊆Γ:=by
  intro x hx
  obtain⟨_,_,he⟩:=mem_biUnion.mp hx
  exact q.sub (hGb.mp he).1
 have hz:∀x∈B,MvPolynomial.aeval (point g w x) F=0:=by
  intro x hx
  obtain⟨P,hP,he⟩:=mem_biUnion.mp hx
  exact q.hGZ (P:=P) x he F (hu P hP)
 have cost:(B.card:ℚ)≤nVi d*owe slots F^3:=by
  obtain⟨D,hD,rfl,hw⟩:=pxB p ht choice
  obtain⟨f,rfl⟩:=hf.pxk
  exact rUw hD hb hw (hc.trans_le hl) hp p hh hz
 have size:(∑P∈U,(hFn N C i E Δ cut pick P).N)≤(B.card:ℚ)/f8Q.scale:=by
  unfold B map₀
  rw[card_biUnion (h4p _ _ _),Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun _ _=>hGY _ _
 apply size.trans
 apply(div_le_iff₀ f8Q.Frame.gj8).mpr
 exact cost.trans (by
  rw[mul_right_comm a.A]
  exact mul_le_mul_of_nonneg_right ha (pow_nonneg (pvx ..) _))
end ahk.Certificate.a9e.Section
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:a5j}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{F:R}{Q:aeH}
private theorem vcK(hy:Q.Y=hXd)(hg:Q.aaK≤1026/1000)
  (h₂:degreeOf 2 F≠0)(hs:hEb.lens.h4x F/Q.Y<Q.aaK):
  wt (fsQ slots) F≤1∧wt (fsP slots) F=2∧wt (fsT slots 1) F≤1:=by
 have h:=(div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
 rw[hy] at h
 have hlow:3/4*intrinsic F+(wt (fsT slots 1) F:ℚ)*(88024/(4*343392)) ≤
   hEb.lens.h4x F:=by
  rw[hXb.kRd,hXb.rate,fy9]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hXb.dFI.aay.1 (Nat.cast_nonneg _))
 replace h:=hlow.trans_lt h
 norm_num[hXd] at h
 have ht:=(mul_le_mul_of_nonneg_left
  (show(1:ℚ)≤degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
  (show(0:ℚ)≤h4z by norm_num[h4z])).trans (h4s F)
 unfold h4z at ht
 have hb:(0:ℚ)≤wt (fsT slots 1) F:=Nat.cast_nonneg _
 have hx:=Lens.h4t h₂ (show intrinsic F<109/100*h4z by
  unfold h4z
  linarith only[hb,h])
 refine⟨hx,le_antisymm ?_ ?_, ?_⟩
 · apply Finset.sup_le
   intro d hd
   have hu:=(Finset.le_sup (f:=fsQ slots) hd).trans hx
   change d 0+d 1+d 2≤1 at hu
   change d 1+2*d 2≤2
   omega
 · have ha:=Nat.pos_of_ne_zero h₂
   obtain⟨d,hd,he⟩:=Finset.exists_mem_eq_sup F.support
    (show F.support.Nonempty from by
     by_contra hz
     rw[Finset.not_nonempty_iff_eq_empty] at hz
     simp[MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d=>d 2)
   rw[MvPolynomial.degreeOf_eq_sup,he] at ha
   refine le_trans ?_ (Finset.le_sup (f:=fsP slots) hd)
   change 2≤d 1+2*d 2
   omega
 · by_contra! hc
   have hf:(2:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast Nat.succ_le_of_lt hc
   linarith only[ht,hf,h]
private theorem vcL(p:Agreement g w Γ h)(hu:h≤1336)
  (hm:¬ Fixed F)(hf:pqO F)
  (hx:wt (fsQ slots) F≤1)(hy:wt (fsP slots) F=2)
  (hb:wt (fsT slots 1) F≤1)(hsub:Δ⊆Γ)
  (hz:∀z∈Δ,MvPolynomial.aeval (point g w z) F=0):
  Δ.card≤1002000000000000:=by
 obtain⟨r,U,V,F₀,a,hc,hw,hd⟩:=p
 have ha:=((ba9 slots).mp hf).2.2 0
 have ha4:wt (fsT slots 0) F≤4000000:=ha.trans (by decide:3999999≤4000000)
 have he:0<wt (fsT slots 0) F+2130706433*wt (fsT slots 1) F:=by
  rw[fy9,fy9]
  change 0<degreeOf 3 F+2130706433*degreeOf 4 F
  unfold ahk.Geo.Fixed at hm
  omega
 have hg:∀z∈Δ,(g z).natDegree≤132407:=by
  intro z h
  have:=hc.degree z (hsub h)
  omega
 have hs:=ahk.Geo.fsR Δ r g w F (wt (fsT slots 0) F)
  (wt (fsT slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
  (hc.inj.mono (show(Δ:Set K)⊆Γ from fun _ h=>hsub h))
  hg (fun z h=>by have:=hw z (hsub h);omega)
 omega
/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.vcJ(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1336)
  (hy:Q.Y=hXd)(hg:Q.aaK≤1026/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (U:Finset (Ideal R))(hU:U⊆hFt N C i Δ cut)
  (cost:∀P∈U,303/10000*weights P≤(hFn N C i E Δ cut pick P).N):
  ∀F:R,Prime F→ ¬Fixed F→pqO F→degreeOf 2 F≠0 →
   Q.Y≤hEb.lens.h4x F →
   hEb.lens.h4x F/Q.Y<Q.aaK →
   hEb.lens.h4x F/Q.Y<hEb.lens.ahw Q →
   ∀I⊆U,(∀P∈I,F∈id P∧weights P≠0) →
   (∑P∈I,weights P)≤2*Q.E*Q.V*Q.Y^2:=by
 intro F _ hm hf h₂ _ hq _ I hI hi
 obtain⟨hx,ho,ht⟩:=vcK hy hg h₂ hq
 let map₀:=aSG N C i cut
 let B:=I.biUnion (fiber Δ map₀)
 have hb:B⊆Γ:=by
  intro x hx
  obtain⟨_,_,he⟩:=mem_biUnion.mp hx
  exact q.sub (hGb.mp he).1
 have hz:∀x∈B,MvPolynomial.aeval (point g w x) F=0:=by
  intro x hx
  obtain⟨P,hP,he⟩:=mem_biUnion.mp hx
  exact q.hGZ (P:=P) x he F (hi P hP).1
 have hsize:=vcL p hu hm hf hx ho ht hb hz
 have size:(∑P∈I,(hFn N C i E Δ cut pick P).N)≤(B.card:ℚ)/f8Q.scale:=by
  unfold B map₀
  rw[card_biUnion (h4p _ _ _),Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun _ _=>hGY _ _
 have lower:(303/10000:ℚ)*(∑P∈I,weights P)≤(B.card:ℚ)/f8Q.scale:=by
  rw[Finset.mul_sum]
  exact le_trans (sum_le_sum fun P hp=>cost P (hI hp)) size
 have upper:(B.card:ℚ)≤1002000000000000:=by exact_mod_cast hsize
 rw[hv,hy]
 unfold Dual.V hXd
 unfold f8Q.scale at lower
 linarith only[he,lower,upper]
end ahk.Certificate.a9e.Section
end
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:a5j}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{P:Ideal R}{Q:aeH}
theorem Regular.vcH(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1336)
  (hy:Q.Y=hXd)(hg:Q.aaK≤1026/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (hp:P∈hFt N C i Δ cut)
  (cost:303/10000*weights P≤(hFn N C i E Δ cut pick P).N)
  (cls:hXb.h4n P):
  hEb.lens.vbf Q {P} id weights:=by
 intro F prime hm hb hlo hq hc I hI hi
 by_cases h₂:degreeOf 2 F=0
 · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
   · rw[h,sum_empty]
     have h₁:=zero_lt_one.trans Q.agl
     have h₂:=Q.volume
     positivity
   have ha':A=P:=mem_singleton.mp (hI ha)
   subst A
   have lower:=hXb.vcI cls prime.ne_zero (hi P ha).1 h₂
   exact(((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw[hy];exact lower)).elim
 exact q.vcJ p hu hy hg he hv E pick weights {P}
  (singleton_subset_iff.mpr hp) (by intro P' hp';rw[Finset.mem_singleton] at hp';subst P';exact cost)
  F prime hm hb h₂ hlo hq hc I hI hi
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo.Weak
open ahk.Geo.Flow ahk.Geo.baE baw baw.baA Finset abk.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{l:Lens τ ι ν}{Q:aeH}{P:Ideal R}
variable{ayn:Finset (Ideal R)}{w:Ideal R→ℚ}{ax:Ideal R→Bool}
private theorem vdj(Q:aeH)(a:Bool):akY a Q.E≤Q.E:=by
 cases a
 · exact Q.agl.le
 exact le_rfl
theorem vdk(ht:Q.aaK*Q.Y≤l.coeff*h4z)
  (hs:∀P∈ayn,w P≠0 →
   Parent P (ax P)∧w P=l.aav Q.E (ax P) P∧nUM l Q P)
  (hb:∀{P:Ideal R}{a:Bool}{f:R}{d:ℕ}{H:Raw},Parent P a →
   dim (ggH P)=3→ baC P f d→ bay P f H →
   bbh f≤5→ bbi f=1→l.h4x f<Q.aaK*Q.Y →
   l.aav Q.E a P≤2*Q.E*Q.V*Q.Y^2):
  l.vbf Q ayn id w:=by
 intro F prime _ _ _ hsmall _ I hI mem
 have hl:=(div_lt_iff₀ Q.degree).mp hsmall
 have hfree:degreeOf 2 F=0:=by
  by_contra hn
  have h₁:(1:ℚ)≤degreeOf 2 F:=by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₂:h4z≤ intrinsic F:=(le_mul_of_one_le_right
   (show 0≤h4z by norm_num[h4z]) h₁).trans (h4s F)
  exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_left h₂ l.positive.le).trans (l.rel F)))
 have one (P:Ideal R) (hP:P∈I):
   F∈P∧(∃H,Graph P H)∧w P≤2*Q.E*Q.V*Q.Y^2:=by
  obtain⟨hm,hw⟩:=mem P hP
  obtain⟨hp,he,f,d,p,hr⟩:=hs P (hI hP) hw
  have hlow:=lt_of_le_of_lt (l.dvd ((p.test F hfree).mp hm) prime.ne_zero) hl
  obtain⟨H,v,hv,hx,hy⟩:=hr.resolve_left hlow.not_ge
  exact⟨hm,⟨H,v.graph⟩,he.le.trans (hb hp hv p v hx hy hlow)⟩
 rcases I.eq_empty_or_nonempty with he|⟨P,hP⟩
 · rw[he,sum_empty]
   have he:=zero_lt_one.trans Q.agl
   have hv:=Q.volume
   positivity
 obtain⟨hm,⟨H,hg⟩,hu⟩:=one P hP
 rw[sum_eq_single_of_mem P hP]
 · exact hu
 intro P' hp' hne
 obtain⟨h',⟨H',hg'⟩,_⟩:=one P' hp'
 exact(hne (rTj hg' hg prime hfree h' hm)).elim
theorem vdl(ht:Q.aaK*Q.Y≤h4z)
  (hy:34265/10000≤Q.Y)(hv:Q.V=Dual.V)
  (hs:∀P∈ayn,w P≠0 →
   Parent P (ax P)∧w P=kRc.aav Q.E (ax P) P∧nUM kRc Q P):
  kRc.vbf Q ayn id w:=by
 apply vdk (ax:=ax) (by change _≤1*h4z;rwa[one_mul]) hs
 intro P a f d H hp _ q v hx hy' _
 change akY a Q.E*a7k P≤_
 have he:=zero_lt_one.trans Q.agl
 refine(mul_le_mul (vdj Q a) (rTg hp q v hy' hx) (hDI hp) he.le).trans ?_
 rw[hv]
 have hv':=Dual.hHe
 refine le_trans (b:=2*Q.E*Dual.V*(34265/10000:ℚ)^2) ?_
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hy 2) (by positivity))
 unfold Dual.V
 linarith only[he]
theorem nUM.vbQ{f:R}{d:ℕ}{H:Raw}(p:baC P f d)(v:bay P f H)
  (hv:dim (ggH P)=3)(hy:1≤bbi f)(ht:Q.aaK*Q.Y≤h4z):
  nUM kRc Q P:=by
 by_cases hh:h4z≤ intrinsic f
 · exact nUM.oAH ⟨f,d,p,ht.trans hh⟩
 have h:=lt_of_not_ge hh
 rw[p.hXe,h4z,Dual.V] at h
 have h₁:(1:ℚ)≤bbi f:=by exact_mod_cast hy
 have h₂:(bbi f:ℚ)≤bbh f:=by exact_mod_cast p.xy
 have h₃:bbi f=1:=by
  by_contra hn
  have ha:(2:ℚ)≤bbi f:=by exact_mod_cast (show 2≤bbi f by omega)
  linarith only[h,h₂,ha]
 have hx:bbh f≤5:=by
  by_contra! hn
  have ha:(6:ℚ)≤bbh f:=by exact_mod_cast (show 6≤bbh f by omega)
  linarith only[h,h₁,ha]
 exact nUM.of_graph p v hv hx h₃
theorem vcN(hg:Q.aaK≤1061/1000)(hy:Q.Y= oaO):Q.aaK*Q.Y≤h4z:=by
 rw[hy]
 exact(mul_le_mul_of_nonneg_right hg (by norm_num[oaO])).trans (by norm_num[oaO,h4z])
theorem vdm(hg:Q.aaK≤1111/1000)(hy:Q.Y=34265/10000):Q.aaK*Q.Y≤h4z:=by
 rw[hy]
 exact(mul_le_mul_of_nonneg_right hg (by norm_num)).trans (by norm_num[h4z])
theorem nUM.u8s(p:igA .full P)(ht:Q.aaK*Q.Y≤h4z):
  nUM kRc Q P:=by
 rcases p with h | ⟨F,d,hq,h⟩
 · contradiction
 exact nUM.oAH ⟨F,d,hq,ht.trans h⟩
theorem vcM(hg:Q.aaK≤1061/1000)(hy:Q.Y= oaO)(hv:Q.V=Dual.V)
  (hs:∀P∈ayn,w P≠0 →
   Parent P (ax P)∧w P=kRc.aav Q.E (ax P) P∧nUM kRc Q P):
  kRc.vbf Q ayn id w:=
 vdl (ax:=ax) (vcN hg hy) (by rw[hy];norm_num[oaO]) hv hs
theorem vbR(hg:Q.aaK≤1111/1000)(hy:Q.Y=34265/10000)(hv:Q.V=Dual.V)
  (hs:∀P∈ayn,w P≠0 →
   Parent P (ax P)∧w P=kRc.aav Q.E (ax P) P∧nUM kRc Q P):
  kRc.vbf Q ayn id w:=
 vdl (ax:=ax) (vdm hg hy) hy.ge hv hs
theorem vdi{d:ℕ}{F:R}(p:baC P F d)(h:h4z≤ intrinsic F):
  1026/1000*h4z≤ intrinsic F:=by
 rw[p.hXe,Dual.V,h4z] at h ⊢
 have h₂:(bbi F:ℚ)≤bbh F:=by exact_mod_cast p.xy
 by_cases hz:bbi F=0
 · rw[hz,Nat.cast_zero] at h ⊢
   have hx:11≤bbh F:=by
    by_contra! hu
    have he:(bbh F:ℚ)≤10:=by exact_mod_cast (show bbh F≤10 by omega)
    linarith only[h,he]
   have he:(11:ℚ)≤bbh F:=by exact_mod_cast hx
   linarith only[he]
 by_cases ht:bbi F=1
 · rw[ht,Nat.cast_one] at h ⊢
   have hx:6≤bbh F:=by
    by_contra! hu
    have he:(bbh F:ℚ)≤5:=by exact_mod_cast (show bbh F≤5 by omega)
    linarith only[h,he]
   have he:(6:ℚ)≤bbh F:=by exact_mod_cast hx
   linarith only[he]
 have he:(2:ℚ)≤bbi F:=by exact_mod_cast (show 2≤bbi F by omega)
 linarith only[he,h₂]
theorem vdh(h:igA .full P){F:R}(hn:F≠0)(hm:F∈P)
  (hz:degreeOf 2 F=0):1026/1000*hXd≤hEb.lens.h4x F:=by
 rcases h with he | ⟨A,d,p,ht⟩
 · contradiction
 refine le_trans ?_ (hEb.lens.dvd ((p.test F hz).mp hm) hn)
 change _≤hEb.rate A
 rw[hGk.rate,show hXd=3/4*h4z by norm_num[hXd,h4z]]
 exact le_add_of_le_of_nonneg (by linarith only[vdi p ht]) (by positivity)
end ahk.Geo.Weak
end
end
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:a5j}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{P:Ideal R}{Q:aeH}
theorem Regular.kRe(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1336)
  (hy:Q.Y=hXd)(hg:Q.aaK≤1026/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (hp:P∈hFt N C i Δ cut)
  (cost:303/10000*weights P≤(hFn N C i E Δ cut pick P).N)
  (cls:ahk.Geo.igA .full P):
  hEb.lens.vbf Q {P} id weights:=by
 intro F prime hm hb hlo hq hc I hI hi
 by_cases h₂:degreeOf 2 F=0
 · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
   · rw[h,sum_empty]
     have h₁:=zero_lt_one.trans Q.agl
     have h₂:=Q.volume
     positivity
   have ha':A=P:=mem_singleton.mp (hI ha)
   subst A
   have lower:=Weak.vdh cls prime.ne_zero (hi P ha).1 h₂
   exact(((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw[hy];exact lower)).elim
 exact q.vcJ p hu hy hg he hv E pick weights {P}
  (singleton_subset_iff.mpr hp) (by intro P' hp';rw[Finset.mem_singleton] at hp';subst P';exact cost)
  F prime hm hb h₂ hlo hq hc I hI hi
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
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
variable{a:Certificate.Interval.gio E}
structure vcP{E:ℚ} (a:Certificate.Interval.gio E)
  (ayn:Finset (Ideal R))(r:Ideal R→Entry):Prop where
 nU0:Lens.ido a.g ayn id (fun P=>(r P).N)
 base:∀P∈ayn,(r P).g≠0 →
  kRc.h4A a.g P∧a.g.f*(r P).g≤(r P).N
 apx:∀P∈ayn,(r P).h≠0 →
  hEb.lens.h4A a.h P∧a.h.f*(r P).h≤(r P).N
structure nh1{E:ℚ} (a:Certificate.Interval.gio E) (N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ}
  (rows:aeP (value M))(i:Bin)(ayn:Finset (Ideal R))(r:Ideal R→Entry):Prop where
 g:kRc.vce N C a.g rows ayn (fun P=>(r P).g)
  (fun P=>(r P).t) (fun P=>(r P).N)
 h:hEb.lens.vce N C a.h rows ayn (fun P=>(r P).h)
  (fun P=>(r P).t) (fun P=>(r P).N)
 B:kBq rows (value 215000) (value i.gap) (E*Dual.V) ayn
  (fun P=>(r P).H) (fun P=>(r P).t)
 J:kBq rows (value 215000) (value i.gap) (E*Dual.V) ayn
  (fun P=>(r P).J) (fun P=>(r P).t)
 jet:a.g.kC6 (kRc.ahw a.g) 3 rows ayn (fun P=>(r P).g)
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
 plane:a.h.kC6 (hEb.lens.ahw a.h) 5 rows ayn (fun P=>(r P).h)
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
theorem kRT.sources(reg:kRT N C E i ayn b r)(ss:hEY N G C E rows)
  (loc:nh3 N C rows ajC l i j)(aav:vcP a ayn r)
  (sg:kRc.vbf a.g ayn id (fun P=>(r P).g))
  (sh:hEb.lens.vbf a.h ayn id (fun P=>(r P).h)):
  nh1 a N C rows i ayn r:=by
 have hg:=reg.anE ss Lens.vbi a.gm ⟨a.gc.size,a.gc.agl,a.gc.volume,a.gc.threshold,a.gc.kRm⟩ aav.nU0 Entry.g sg (by
  intro P hp hw
  have hn:P≠ ⊥ := by
   intro he
   apply hw
   rw[Entry.g,(reg.idle P hp he).1]
   rfl
  refine⟨hn,?_,aav.base P hp hw⟩
  unfold Entry.g at hw ⊢
  split_ifs at hw ⊢
  · exact reg.jet P hp hn
  contradiction)
 have inv:Lens.ido a.h ayn id (fun P=>(r P).N):=by
  intro F hf hu hs ad3 I hI hi
  rw[a.aas]
  rw[a.aEO] at ad3
  exact aav.nU0 F hf hu hs ad3 I hI hi
 have hh:=reg.anE ss (Lens.vbk hEb) a.hm ⟨a.hc.size,a.hc.agl,a.hc.volume,a.hc.threshold,a.hc.kRm⟩ inv Entry.h sh (by
  intro P hp hw
  have hn:P≠ ⊥ := by
   intro he
   apply hw
   rw[Entry.h,(reg.idle P hp he).1]
   rfl
  refine⟨hn,?_,aav.apx P hp hw⟩
  unfold Entry.h at hw ⊢
  split_ifs at hw ⊢
  · exact reg.first P hp hn
  contradiction)
 exact⟨hg,hh,reg.outer ss loc.valid hEb Entry.H ss.left reg.first
  (fun P hp he=>(reg.idle P hp he).2.1),
  reg.outer ss loc.valid hFU Entry.J ss.right reg.second
   (fun P hp he=>(reg.idle P hp he).2.2),
  ss.nVh loc.lower hg,ss.idA loc.lower hh⟩
end ahk.Geo
end
end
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
theorem hGk.vc3(p:hGk){axis:Bool}(hp:Parent P axis)(he:0<E):
  (akY axis E*a7k P)/2≤p.a9j E axis P:=by
 rw[hGk.a9j,hGk.H,mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
 have hi:0≤p.I P:=div_nonneg
  (gdM ((hDS hDM p.gu).cons hDM) hp.size.le) (by norm_num)
 exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) p.β_pos).le)
theorem kRT.hGm(reg:kRT N C E i ayn b r)(hp:P∈ayn)
  (hn:P≠ ⊥)(he:0<E):
  0≤(r P).G∧(r P).G/2≤(r P).H∧(r P).G/2≤(r P).J:=by
 have u:=reg.parent P hp hn
 rw[reg.jet P hp hn,reg.first P hp hn,reg.second P hp hn]
 exact⟨mul_nonneg (mult_pos he _).le (hDI u),
  hEb.vc3 u he,hFU.vc3 u he⟩
theorem kRT.vc2(reg:kRT N C E i ayn b r)
  (hg:a.g.aaK≤1061/1000)(hy:a.g.Y= oaO)
  (site:∀P∈ayn,(r P).g≠0→ Weak.nUM kRc a.g P):
  kRc.vbf a.g ayn id (fun P=>(r P).g):=by
 apply Weak.vcM (ax:=b) hg hy a.gc.volume
 intro P hp hw
 have hn:P≠ ⊥ := by
  intro he
  apply hw
  rw[Entry.g,(reg.idle P hp he).1]
  rfl
 refine⟨reg.parent P hp hn,?_,site P hp hw⟩
 rw[a.gc.agl]
 unfold Entry.g at hw ⊢
 split_ifs at hw ⊢
 · exact reg.jet P hp hn
 contradiction
theorem kRT.vcT(reg:kRT N C E i ayn b r)
  (ss:hEY N G C E rows)(loc:nh3 N C rows ajC l i j)
  (aav:vcP a ayn r)(hg:a.g.aaK≤1061/1000)
  (hy:a.g.Y= oaO)(hh:a.h.aaK≤1)
  (site:∀P∈ayn,(r P).g≠0→ Weak.nUM kRc a.g P):
  nh1 a N C rows i ayn r:=
 reg.sources ss loc aav (reg.vc2 hg hy site) (hEb.lens.kRj hh)
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Dual
open scoped Classical
variable[iρ:bpB]
def nh6(C:nfu):nfu:={C with aaK:=1000}
theorem nh6.valid{Q:aeH}{d:nfu}{S:ℕ}{cut:ℚ}
  (h:d.Valid Q S cut):(nh6 d).Valid (oAu Q) S cut:=by
 refine⟨h.den,h.volume,h.degree,h.aAY,h.agl,h.positive,
  h.kXI,h.slope,h.intercept',h.slope',h.transition,h.limit,h.length,h.cubic,
  ?_,h.af6,?_,?_⟩
 · norm_num[nh6,oAu,rat]
 · intro hg;norm_num[nh6] at hg
 intro hg;norm_num[nh6] at hg
theorem d06.vcU{k M:ℕ}{E:ℚ}{a b:Interval.gio E}
  {i:Bin}{p:avX}{d:rcN}(r:d06 k M i p a b d)
  (hi:i.check=true)(hc:vbg a b)(t:nfv)
  (hj:t.test i M 3 Span.J 1 (nh6 b.hl) aOL.bpD.r4 aOL.bpD.p4
   (d.pRY.cap i) p=true):
  idq M i p a b (d.pRY.cap i):=by
 obtain⟨u,hu⟩:=r
 simp only[pRD.test,Bool.and_eq_true] at hu
 obtain⟨⟨⟨⟨⟨⟨hG,hH⟩,hg⟩,hh⟩,ho⟩,_⟩,_⟩:=hu
 obtain⟨_,_,_,yg,yh,fg,fh,ha,hl⟩:=hc
 exact⟨yg,yh,fg,fh,ha,hl,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic b.gv hG,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic b.hv hH,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic (nh6.valid b.hv) hj,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic a.gv hg,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic a.hv hh,
  pRD.srq (a:=a) ho⟩
end ahk.Certificate.a9e.a9c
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
/-- Row-independent assumptions on the actual pair of schedules. -/
structure kRb(a b:Certificate.Interval.gio E):Prop where
 gbT:vbg a b
 base:a.g.aaK≤1061/1000
 apx:a.h.aaK≤1
 avN:b.g.aaK≤1
 forward:b.h.aaK≤1026/1000
 slope:14≤E
 limit:a.g.L≤11
 kRm:nVi 76142≤a.g.A*f8Q.scale
theorem kRb.gate(t:kRb a b)(hv:kRa v P)
  (hsite:v= .weak→ Weak.nUM kRc a.g P)
  (hu:v.gcl):Weak.nUM kRc a.g P:=by
 cases v<;>simp[Family.gcl] at hu
 · exact Weak.nUM.u8s hv (Weak.vcN t.base t.gbT.1.1)
 exact hsite rfl
theorem Regular.kRk(q:Regular N C i j g w Γ Δ cut)
  (s:hD7 N G C E L f ls i j)(pick:Ideal R→Family)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH p (hFn N C i E Δ cut pick P)):
  let r:=hFn N C i E Δ cut pick P
  3/100*r.G≤r.N∧303/10000*r.H≤r.N:=by
 have reg:=q.hGt E pick s.hFQ.gap
 have hu:=reg.hGm hp hn s.hFy.scale.aaS
 have hi:=o.2.2.1
 norm_num[Dual.val,Dual.unit,rat] at hi
 dsimp only
 constructor<;>linarith only[hu.1,hu.2.1,hi]
theorem Regular.vcO(q:Regular N C i j g w Γ Δ cut)
  (pk:Agreement g w Γ h)(lo:1097≤h)(hi:h≤1336)
  (ht:264940000000000000=Γ.card)
  (s:hD7 N G C E L f ls i j)(t:kRb a b)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (pick:Ideal R→Family)(hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (hv:kRa v P)
  (site:v= .weak→ Weak.nUM kRc a.g P)
  (o:hEH p (hFn N C i E Δ cut pick P)):
  idm p (hEJ (hFn N C i E Δ cut pick P) v):=by
 have reg:=q.hGt E pick s.hFQ.gap
 have inv:=q.kRg pk ht ⟨lo,by omega⟩ (.inl ⟨by omega,rfl⟩) _ t.limit t.kRm E pick
 have cost:=(q.kRk s pick hp hn o).2
 refine reg.tick hp hn s hc hx inv t.gbT.1 t.gbT.2.1 t.gbT.2.2.1 hv o
  (reg.hGm hp hn s.hFy.scale.aaS).2.1
  (fun _=>kRc.kRj t.avN) ?_ ?_
  (fun _=>hEb.lens.kRj t.apx)
 · intro hfull
   subst v
   exact q.kRe pk hi hc.gXm t.forward (by rw[b.hc.agl];exact t.slope)
    b.hc.volume E pick _ hp cost hv
 intro hu
 left
 apply Weak.vcM (ax:=hGo) t.base t.gbT.1.1 a.gc.volume
 intro J hJ _
 obtain rfl:=mem_singleton.mp hJ
 refine⟨reg.parent _ hp hn,?_,t.gate hv site hu⟩
 rw[a.gc.agl]
 exact reg.jet _ hp hn
theorem Regular.kRn(q:Regular N C i j g w Γ Δ cut)
  (pk:Agreement g w Γ h)(lo:1097≤h)(hi:h≤1336)
  (ht:264940000000000000=Γ.card)
  (s:hD7 N G C E L f ls i j)(t:kRb a b)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (pick:Ideal R→Family)(hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (hv:hXb.a6J P)
  (hd:(hFn N C i E Δ cut pick P).N≤val 668300000∨hXb.h4n P)
  (o:hEH p (hFn N C i E Δ cut pick P)):
  idn p (hEJ (hFn N C i E Δ cut pick P) .front):=by
 have reg:=q.hGt E pick s.hFQ.gap
 have inv:=q.kRg pk ht ⟨lo,by omega⟩ (.inl ⟨by omega,rfl⟩) _ t.limit t.kRm E pick
 have cost:=(q.kRk s pick hp hn o).2
 refine reg.idr hp hn s hc hx inv t.gbT.1.2 t.gbT.2.2.1 hv hd o ?_
  (hEb.lens.kRj t.apx)
 exact fun hh=>q.vcH pk hi hc.gXm t.forward
  (by rw[b.hc.agl];exact t.slope) b.hc.volume E pick _ hp cost hh
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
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
namespace hGk
variable(p:hGk)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem rRS:(0:ℚ)<p.W:=by
 rw[p.rRR]
 have:=p.β_pos
 have:=Dual.hHe
 positivity
theorem inside(q:bbV N G C)(hs:kCp G C E)(hs':0≤ s)(hb:0≤b)
  (hr:0≤r)(hF:hJH N p.π p.D (unitC C))
  (hP:Parent P axis)(ha:z+r≤age N C P)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,hHr N C (M i) (d₀ i) z s b r)
  (hh:∀i∈U₀,P≤M i):
  (∑i∈U₀,p.cfa E b r (M i) (d₀ i))≤p.a9j E axis P/(E*Dual.V):=by
 have hi:=p.ind hP.prime hP.dGM
 have hd:dim (p.image P)=2:=Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
 have hz (i:ι):kCr z b (d₀ i)≤z:=by unfold kCr;split<;>linarith
 have he:=hF.inside (W:=p.W) (a:=z+r) (q:=fun i=>p.cost E (M i) (d₀ i)) (k:=d₀)
  (z:=fun i=>kCr z b (d₀ i)) (low:=fun _=>kCu (z+r) z s r)
  (g:=rqh axis G C) p.rRS (hFj ..) (p.prime hP.prime hi) hd
  (by decide) (Fintype.card_fin _) (p.kCw hn hp)
  (fun i h=>p.kCL q hs (hp i h) (ht i h) (z+r))
  (by
   intro i h
   obtain⟨Q,hQ⟩:=p.rRU q (hp i h)
   exact⟨_,Q,(p.rRY hs (hp i h)).le,p.rRX q hP (hp i h) (hh i h) hQ⟩)
  (by
   intro i h j hj _
   apply(hz i).trans
   interval_cases j<;>simp[kCu]<;>linarith)
  (by
   intro i h
   rw[p.rRW hP.prime hi]
   exact ha) (fun i _=>(hz i).trans (by linarith))
 have hfix:(∑i∈U₀,arh (z+r) (kCr z b (d₀ i)) (kCu (z+r) z s r)
   (p.cost E (M i) (d₀ i)) (d₀ i) 2)= ∑i∈U₀,p.cfa E b r (M i) (d₀ i):=
  sum_congr rfl (fun i h=>hEU.rRT hr (hp i h).small)
 rw[hfix,←p.rRZ hs hP] at he
 exact(le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
  (le_of_mul_le_mul_right he (hEU.hFh hs axis))) p.rRS)
end hGk
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo a9c f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A P:Ideal R}{E:ℚ}{D:Certificate.Interval.gio E}
open ahk.Dual
/-- Each nonempty group of children is paid by the height of its common parent. -/
theorem Regular.hG3{d8m:List Bin}(pick:Ideal R→Family)(q:Regular N C i j g w Γ Δ cut)
  (s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hne:P≠ ⊥){agx:ℚ}
  (side:agx≤hDi.V*E):
  agx*(hFn N C i E Δ cut pick P).Q≤(hFn N C i E Δ cut pick P).H:=by
 let U:=hGf (hGd Δ cut) (hFq N C i) P
 let r:=hE5 i N C P-value 215000
 have he:=s.hFy.scale.aaS
 have hu:=(q.hFr hp hne).1
 have ht (a:Ideal R) (ha:a∈U):q.children.hEc a=r:=by
  change hE5 i N C (hFq N C i a)-value 215000=_
  rw[(mem_filter.mp ha).2]
 have hval (a:Ideal R) (ha:a∈U):Child a (nX8 a):=
  q.children.valid a (mem_filter.mp ha).1
 have hz:0≤r:=by
  apply sub_nonneg.mpr
  rw[hE5,ite_eq_right hne]
  exact le_max_left ..
 have hQ:(hFn N C i E Δ cut pick P).Q =
   ∑a∈U,hEb.cfa E (value 170000) r a (nX8 a):=by
  apply sum_congr rfl
  intro a ha
  change hEb.cfa E _ (q.children.hEc a) a _=_
  rw[ht a ha]
 have hH:(hFn N C i E Δ cut pick P).H=hEb.a9j E (hGo P) P:=
  ite_eq_right hne
 rw[hQ,hH]
 rcases U.eq_empty_or_nonempty with ho|⟨a,ha⟩
 · rw[ho,sum_empty,mul_zero]
   exact hEb.hF7 he hu
 have high:value 215000+r≤age N C P:=by
  have hx:=q.kid (mem_filter.mp ha).1
  have hh:=(hFo N C i a).low q.time hx.1 hx.2.2.1
  rw[(mem_filter.mp ha).2,hE5,ite_eq_right hne] at hh
  have h:value 215000<value 900000:=by norm_num[value,rat]
  have hv:=(lt_max_iff.mp hh).resolve_left h.not_gt
  unfold r
  rw[hE5,ite_eq_right hne,max_eq_right (h.trans hv).le,add_sub_cancel]
 have hfee:=hEb.inside (z:=value 215000) (s:=value j.gap)
  (b:=value 170000) (r:=r) (d₀:=nX8) (M:=id) (U₀:=U) s.hFy.weights s.hFy.scale
  (gcn _) (gcn _) hz s.hFy.left.hE4 hu high
  (fun u h v h'=>q.children.separate u (mem_filter.mp h).1 v (mem_filter.mp h').1)
  hval (fun u h=>by rw[←ht u h];exact q.children.d5e u (mem_filter.mp h).1)
  (fun u h=>by rw[←(mem_filter.mp h).2];exact(hFo N C i u).cover)
 have nn:0≤ ∑a∈U,hEb.cfa E (value 170000) r a (nX8 a):=
  sum_nonneg fun t ht=>hEb.hFR he (gcn _) hz (hval t ht)
 apply le_trans (mul_le_mul_of_nonneg_right side nn)
 change Dual.V*E*_≤_
 rw[mul_comm Dual.V,mul_comm]
 exact(le_div_iff₀ (mul_pos he Dual.hHe)).mp hfee
end ahk.Certificate.a9e.Section
end
end
end
end
section
set_option synthInstance.maxHeartbeats 180000
section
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
theorem dZQ(A₀ B₀:ℕ)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (hlift:dQC g w t h τ C)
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
namespace dQE.kRE
open baw.Lift.d3g
open abk.a5m.Orbit.mVV (mVZ mV2)
open scoped Classical
def aaK(i:ℤ):ℤ:=
 100000000*aaL nf3 4783 4000000 343000 i -
 11168834*(4000000*343000*92151602049024)*3*i*88024*6
theorem gh2:0≤aaK 1097∧0≤aaK 1144:=by decide+kernel
theorem affine(l t i:ℤ):
  (t-l)*aaK i=(t-i)*aaK l+(i-l)*aaK t:=by
 unfold aaK aaL cfs.dQK
 ring
theorem kRP(hl:1097≤h)(hu:h≤1144):
  ajh 64468 88021 28892 4783 h:=by
 refine⟨by omega,?_,by decide,by decide,by decide,by omega,by omega⟩
 exact(dZ3 64468 88021 28892 hu).trans (by decide+kernel)
theorem nmm(hl:1097≤h)(hu:h≤1144):
  (11168834:ℤ)*(4000000*343000*92151602049024)*(3*(h:ℤ))*88024*6 ≤
   100000000*principal 64468 88021 28892 4783 3999999 342999 h:=by
 have hf:0≤aaK h:=by
  apply nonneg_of_mul_nonneg_right _ (by decide:(0:ℤ)<1144-1097)
  rw[affine]
  exact add_nonneg (mul_nonneg (by omega) gh2.1) (mul_nonneg (by omega) gh2.2)
 have e:=dQ0 nf4 4783 4000000 343000 h (by decide)
  (by decide) (kRP hl hu).stop
 apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num:(0:ℤ)≤100000000))
 unfold aaK at hf
 linarith only[hf]
open Polynomial
theorem nhR{n:ℕ}{H T:Polynomial L}
  (hH:H.Monic)(hd:H.natDegree=n)(hT:T≠0)(ht:T.natDegree=n)
  (hdiv:H∣T)(φ:L →+* L):
  T.roots.toFinset.card≤(H.map φ).roots.toFinset.card:=by
 obtain⟨Q,hQ⟩:=hdiv
 have hz:H*Q≠0:=hQ ▸ hT
 have hq:Q≠0:=right_ne_zero_of_mul hz
 have hdq:Q.natDegree=0:=by
  rw[hQ,natDegree_mul hH.ne_zero hq] at ht
  omega
 have hr:Q.roots=0:=Multiset.card_eq_zero.mp
  (Nat.eq_zero_of_le_zero (Polynomial.card_roots' Q |>.trans_eq hdq))
 rw[hQ,Polynomial.roots_mul hz,hr,add_zero]
 have hs:H.roots.toFinset.image φ⊆(H.map φ).roots.toFinset:=by
  intro y hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  rw[Multiset.mem_toFinset,mem_roots (hH.map φ).ne_zero,Polynomial.IsRoot.def,
   Polynomial.eval_map_apply]
  have hh:H.eval x=0:=(mem_roots hH.ne_zero).mp (Multiset.mem_toFinset.mp hx)
  rw[hh,map_zero]
 have hh:=Finset.card_le_card hs
 rwa[Finset.card_image_of_injective _ φ.injective] at hh
def aav(h m:ℕ):=47207+h-2*m
def c6T(h m:ℕ):=1000*(47207+h)≤42054*h+2000*m
theorem no9(c:Chord r g t B V F a w)
  (hm:∀z∈t,178276≤(marks r (g z)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144)
  (he:c6T (B.natDegree+a) (d3i B)):
  let h:=B.natDegree+a
  ∃v≤h,1000*aav h v≤14018*(3*h) ∧
   ∃nh U,dZU 88021 28892 (altitude 64468 88021 28892 nh)
    3999999 342999 g w t (2*nh-h) (aav h v) (3*h) (3*h)
    (principal 64468 88021 28892 4783 3999999 342999 h) U:=by
 let k:=B.natDegree+a
 let n:=B.natDegree
 have hk:1097≤k:=by unfold k;omega
 have ht:k≤1144:=hu
 have hnk:n≤k:=by unfold n k;omega
 have hab:B.natDegree+k≤a+2*n:=by unfold n k;omega
 obtain⟨J,hJ,hD,hB,hroots⟩:=nhX (mVZ 0 B) n (by rw[mV2])
 obtain⟨m,hml,hcoast,_⟩:=nhW (h:=k) c J hJ hD hB
  (by omega) hnk (by unfold n k;omega) hab (by omega)
 obtain⟨H,Q,hH,hd,hdiv,hm',hb,crt,nodes,labs,blocks⟩:=hcoast
 let v:=d3i B
 have hp:v≤n:=by
  unfold v d3i n
  exact(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (mV2 _ _))
 have hv:v≤k:=hp.trans hnk
 have ad3:1000*aav k v≤14018*(3*k):=by
  unfold aav v
  unfold c6T at he
  unfold k
  omega
 refine⟨v,hv,ad3,?_⟩
 have hdeg:∀z∈t,(g z).natDegree≤131071+(2*n-k):=by
  intro z hz
  have hg:=c.degree z hz
  unfold n k
  omega
 have lift:dQC g w t k (aav k v) (3*k):=by
  refine⟨by omega,by unfold aav;omega,n,hnk,by unfold n k;omega,by unfold n;omega,
   hdeg,Q,crt,nodes,labs,n-v,by unfold aav;omega,by omega,?_,?_⟩
  · intro i
    obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=blocks i
    exact⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃.trans (Nat.sub_le _ _),h₄,h₅⟩
  intro i
  have hz:mVZ 0 B≠0:=by
   intro hz
   have h:=mV2 0 B
   rw[hz,natDegree_zero] at h
   omega
  have hh:v≤(Q.block i).roots.toFinset.card:=by
   rw[hb]
   exact nhR hH hd hz (mV2 0 B) hdiv (d3g.mV4 i)
  rw[Q.degree]
  omega
 exact dZQ 3999999 342999 hm lift (kRP hk ht) (by omega)
end dQE.kRE
end baw.avW.Mixed
end
end
section
noncomputable section
namespace baw.Lift.d3g
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset a6C dZW
open abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (hasse2 kdL)
open scoped Classical
open mVV
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a h:ℕ}{w:K}
private theorem nhT(P:Polynomial L)(hp:P≠0)(n:ℕ):aNC (P^n) P:=by
 induction n with
 | zero=>rw[pow_zero];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | succ n ih=>
  obtain⟨a,ha⟩:=ih.first
  obtain⟨b,hb⟩:=ih.second
  rw[pow_succ]
  refine⟨mul_ne_zero ih.regular hp,⟨a+P.derivative,?_⟩,⟨b+a*P.derivative+P*hasse2 P,?_⟩⟩
  · rw[derivative_mul]
    linear_combination P*ha
  · rw[kdL]
    linear_combination P*hb+P*P.derivative*ha
private theorem nhS{P Q R T:Polynomial L}(p:aNC P R)(q:aNC Q T):
  aNC (P*Q) (R*T):=by
 obtain⟨a,ha⟩:=p.first
 obtain⟨b,hb⟩:=p.second
 obtain⟨c,hc⟩:=q.first
 obtain⟨d,hd⟩:=q.second
 refine⟨mul_ne_zero p.regular q.regular,⟨T*a+R*c,?_⟩,⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
 · rw[derivative_mul]
   linear_combination T*Q*ha+R*P*hc
 · rw[kdL]
   linear_combination T^2*Q*hb+R^2*P*hd+R*T^2*Q.derivative*ha+R*T*P*a*hc
private theorem nhU(S:Finset L)(f:L→ L)(e:L→ℕ):
  aNC (∏x∈S,(Polynomial.X-Polynomial.C (f x))^e x) (∏x∈S,(Polynomial.X-Polynomial.C (f x))):=by
 induction S using Finset.induction_on with
 | empty=>simp only[prod_empty];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | @insert a s ha ih=>
  rw[prod_insert ha,prod_insert ha]
  exact nhS (nhT _ (X_sub_C_ne_zero _) _) ih
private theorem nhV(H:Polynomial L)(hm:H.Monic):
  let p:=H.roots.toFinset.card
  let m:=(H.roots.toFinset.filter fun x=>H.roots.count x=1).card
  m≤p∧2*p≤H.natDegree+m∧p≤H.natDegree ∧
  ∀φ:L →+* L,p≤(H.map φ).roots.toFinset.card ∧
   kbQ (H.map φ) (H.natDegree+2*p) H.natDegree:=by
 intro p m
 let s:=H.roots.toFinset
 let e:=fun x=>H.roots.count x
 let t:=s.filter fun x=>e x=1
 have hd: ∑x∈s,e x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hP:∀(φ:L →+* L),H.map φ= ∏x∈s,(Polynomial.X-Polynomial.C (φ x))^e x:=by
  intro φ
  have h:=(IsAlgClosed.splits H).eq_prod_roots
  rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
  conv_lhs=>rw[h]
  rw[Polynomial.map_prod]
  simp only[Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl
 have he (x:L) (hx:x∈s):0<e x:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 have hsmall:s.card≤H.natDegree:=by
  rw[←hd]
  simpa only[sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _=>(1:ℕ)) he)
 have hlow:2*s.card≤H.natDegree+t.card:=by
  have he': ∑_x∈s,(2:ℕ)≤ ∑x∈s,(e x+if e x=1 then 1 else 0):=by
   exact sum_le_sum fun x hx=>by have:=he x hx;split<;>omega
  rw[sum_add_distrib,←sum_filter,hd] at he'
  simpa[t,mul_comm] using he'
 refine⟨Finset.card_filter_le ..,hlow,hsmall,?_⟩
 intro φ
 constructor
 · have hs:s.image φ⊆(H.map φ).roots.toFinset:=by
    intro y hy
    obtain⟨x,hx,rfl⟩:=mem_image.mp hy
    rw[Multiset.mem_toFinset,mem_roots (hm.map φ).ne_zero,Polynomial.IsRoot.def,
     Polynomial.eval_map_apply]
    have hh:H.eval x=0:=
     (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    rw[hh,map_zero]
   have hh:=Finset.card_le_card hs
   rwa[Finset.card_image_of_injective _ φ.injective] at hh
 have hclr:aNC (H.map φ) (∏x∈s,(Polynomial.X-Polynomial.C (φ x))):=
  (hP φ).symm ▸ nhU s φ e
 refine⟨_,H.map φ,∅,hclr,(monic_prod_X_sub_C φ s).ne_zero,?_,?_,by simp,by simp⟩
 · rw[natDegree_map_eq_of_injective φ.injective,
    natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C (φ x))]
   simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
   exact le_rfl
 exact(natDegree_map_eq_of_injective φ.injective H).le
theorem d3j(c:Chord r g t B V F a w)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144):
  let k:=B.natDegree+a
  let v:=d3i B
  v≤k∧ ∀C τ:ℕ,6≤C→k+2*v≤C→ C≤τ→47207+k≤τ+2*v →
   dQC g w t k τ C:=by
 intro k v
 let n:=B.natDegree
 have hnk:n≤k:=by unfold n k;omega
 have hab:B.natDegree+k≤a+2*n:=by unfold n k;omega
 obtain⟨J,hJ,hD,hB,hroots⟩:=nhX (mVZ 0 B) n (by rw[mV2])
 obtain⟨m,hml,hcoast,_⟩:=nhW (h:=k) c J hJ hD hB
  (by unfold k;omega) hnk (by unfold n k;omega) hab (by unfold k;omega)
 obtain⟨H,Q,hH,hd,hdiv,hm',hb,crt,nodes,labs,blocks⟩:=hcoast
 have hz:mVZ 0 B≠0:=by
  intro hz
  have h:=mV2 0 B
  rw[hz,natDegree_zero] at h
  omega
 have hcard:H.roots.toFinset.card=v:=by
  apply le_antisymm
  · exact Finset.card_le_card (show H.roots.toFinset⊆(mVZ 0 B).roots.toFinset by
     intro x hx
     rw[Multiset.mem_toFinset,mem_roots hz]
     exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdiv
      ((mem_roots hH.ne_zero).mp (Multiset.mem_toFinset.mp hx)))
  · have hh:=baw.avW.Mixed.dQE.kRE.nhR hH hd hz (mV2 0 B)
      hdiv (RingHom.id L)
    rw[Polynomial.map_id] at hh
    exact hh
 have sp:=nhV H hH
 dsimp only at sp
 rw[hd,hcard] at sp
 obtain⟨_,_,hp,hsp⟩:=sp
 refine⟨hp.trans hnk,?_⟩
 intro C τ h6 hx hc ht
 have hdeg:∀z∈t,(g z).natDegree≤131071+(2*n-k):=by
  intro z hz
  have hg:=c.degree z hz
  unfold n k
  omega
 refine⟨h6,hc,n,hnk,by unfold n k;omega,by unfold n;omega,
  hdeg,Q,crt,nodes,labs,n-v,by omega,by omega,?_,?_⟩
 · intro i
   rw[hb]
   obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=(hsp (mV4 i)).2
   exact⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃,h₄,h₅⟩
 intro i
 have hh:v≤(Q.block i).roots.toFinset.card:=by
  rw[hb]
  exact(hsp (mV4 i)).1
 rw[Q.degree]
 omega
end baw.Lift.d3g
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA abk.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
open ghP.Curve (Model nfQ nf5 value)
open dRo.dTh (bb9 dVZ)
open bd8.dTh (nfR nfX)
open bd8.bd9 (bec)
def d3k:ℚ:=11048/((129/1000)*bb9:ℚ)
theorem nfZ{h:ℕ}(hh:h≤1144)(d:ℕ):
  nfX 178276 (131071+h) (d,0,0,0)≤ max 18720360 (11048*d):=by
 change (131071+h-121239)*(d-0)+bec (d-0)+(131071+h)*0≤_
 rw[Nat.sub_zero,mul_zero,add_zero,show 131071+h-121239=9832+h by omega]
 have hb:(9832+h)*d≤10976*d:=Nat.mul_le_mul_right d (by omega)
 by_cases hx:10≤d
 · rw[bec,if_pos hx]
   by_cases hd:d≤1694
   · have hc:10976*d+121000≤18720360:=by omega
     exact(Nat.add_le_add_right hb 121000).trans (le_max_of_le_left hc)
   have hc:10976*d+121000≤11048*d:=by omega
   exact(Nat.add_le_add_right hb 121000).trans (le_max_of_le_right hc)
 rw[bec,if_neg hx]
 have hc:10976*d+140905≤18720360:=by omega
 exact(Nat.add_le_add_right hb 140905).trans (le_max_of_le_left hc)
private theorem nf1{d:ℕ}(h:d3k*d<1):
  1000*(11048*d)<129*bb9:=by
 rw[d3k,div_mul_eq_mul_div] at h
 have hv:=(div_lt_iff₀ (by positivity)).mp h
 norm_num[bb9] at hv ⊢
 exact_mod_cast (show(1000:ℚ)*(11048*d)<274861129857 by linarith only[hv])
private theorem nf2{h d:ℕ}(hh:h≤1144)(hl:d3k*d<1):
  1000*nfX 178276 (131071+h) (d,0,0,0)<129*bb9:=by
 have ha:=nfZ hh d
 have hb:=nf1 hl
 unfold bb9 at *
 omega
theorem nfY{h d:ℕ}(hh:h≤1144)(hl:d3k*d<1):
  (nfR 178276 (131071+h) (d,0,0,0):ℚ)≤10000*cost (d3k*d):=by
 have hx:=nf2 hh hl
 have hw:0≤d3k:=by norm_num[d3k,bb9]
 have hm:=mWJ (mul_nonneg hw (Nat.cast_nonneg d)) hl
 rcases le_max_iff.mp (nfZ hh d) with hd|hd
 · have hc:=(ghP.Curve.nfT hd).2
   exact(Nat.cast_le.mpr hc).trans (by push_cast;linarith only[hm])
 unfold nfR
 dsimp only
 rw[Nat.cast_max]
 refine max_le ?_ (nfS hx hl ?_)
 · push_cast
   linarith only[hm]
 · have hd':=Nat.cast_le (α:=ℚ) |>.mpr hd
   rw[d3k]
   push_cast at hd' ⊢
   norm_num[bb9]
   linarith only[hd']
variable{r:I→K}{B V:Polynomial K}{g G₀:a5j}
variable{w:K}{a h:ℕ}{Δ Γ:Finset K}{f:MvPolynomial (Fin 2) Ω}
private theorem nf0(q:Chord r g Γ B V G₀ a w)
  (akt:∀z∈Γ,178276≤(marks r (g z)).card)(hdeg:B.natDegree≤a+h)(hh:h≤1144)
  (hs:Δ⊆Γ)(hf:f≠0)(hl:d3k*depth f<1)
  (hv:∀z∈Δ,aeval (pair g w z) f=0):
  (Δ.card:ℚ)≤cost (d3k*depth f)*area f+(length f+depth f):=by
 rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
 · simpa[area,depth,he] using horizontal hf he hv
 let M:Model:=⟨r,h,w⟩
 let G:nfQ M Γ:=⟨g,fun z hz=>
  { bad:=⟨marks r (g z),akt z hz⟩
    ggZ:=by
     right
     have hg:=q.degree z hz
     simp only[M]
     omega
    gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 },q.inj⟩
 obtain⟨F,hn,h₁,h₂,hd,ha,hf⟩:=descend hf
 have hy (z:K):((algebraMap dVZ Ω) ∘ nf5 value M G z ∘ nf7)=pair g w z:=by
  funext i
  fin_cases i<;>rfl
 have hp:1000*nfX 178276 (131071+M.gfZ.toNat) (degreeOf 1 f,0,0,0)<129*bb9:=by
  simpa only[M,Int.toNat_natCast] using nf2 hh hl
 have hz:degreeOf 1 f<bb9:=by
  have hx:=nf1 hl
  unfold depth bb9 at *
  omega
 have ht:=ghP.Curve.nf6 M G (by simp[M]) (by simp[M];omega) hs hn h₁ h₂ hd ha
  he (Nat.le_succ _) hz hp le_rfl (fun z hz=>hf _ (by rw[hy];exact hv z hz))
 have ht':10000*(Δ.card:ℚ)≤10000*(degreeOf 1 f:ℚ)+10000*(degreeOf 0 f:ℚ) +
   (nfR 178276 (131071+h) (degreeOf 1 f,0,0,0):ℚ)*degreeOf 1 f*degreeOf 0 f:=by
  exact_mod_cast (show 10000*Δ.card≤10000*degreeOf 1 f+10000*degreeOf 0 f +
   nfR 178276 (131071+h) (degreeOf 1 f,0,0,0)*degreeOf 1 f*degreeOf 0 f by
    simpa only[M,Int.toNat_natCast] using ht)
 have hc:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (nfY hh hl)
   (Nat.cast_nonneg (α:=ℚ) (degreeOf 1 f))) (Nat.cast_nonneg (α:=ℚ) (degreeOf 0 f))
 unfold area length depth at *
 push_cast
 linarith only[ht',hc]
theorem d3l(q:Chord r g Γ B V G₀ a w)
  (akt:∀z∈Γ,178276≤(marks r (g z)).card)(hdeg:B.natDegree≤a+h)(hh:h≤1144)
  (hs:Δ⊆Γ):dQF (pair g w) Δ d3k:=by
 intro f hf hl
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 exact nf0 q akt hdeg hh ((filter_subset _ _).trans hs) hf.ne_zero hl
  (fun z hz=>(ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)
end ahk.Geo.ahm
end
noncomputable section
namespace baw.avW.Mixed.dQE.kRE
open baw.avW baw.Lift baw.dZS dRo.dRq dRp.dRn dRo.dRr
open dZX.dZY (dZ1)
open a6C (L a7X)
open dZW (d0b)
open abk.Protocol abk.a5m abk.a5m.Orbit
open Module Finset
variable{r:I→K}{g:a5j}{t:Finset K}{h τ C:ℕ}{w:K}
def nfU(A B h:ℕ):ℤ:=
 36*((A:ℤ)*B*(780010554152270428*h-305851942665948666167) -
  ((A:ℤ)+B)*h*0x33a7f0305eef0b6a7f0)
theorem nfV(A B h:ℕ)(ha:0<A)(hb:0<B)(hh:2*h≤131071+h):
  nfU A B h≤baw.avW.Mixed.principal 64468 88021 28892 4783 (A-1) (B-1) h:=by
 refine le_trans ?_ (dQ0 nf4 4783 A B h ha hb hh)
 have he:aaL nf3 4783 A B h=nfU A B h+12*(A:ℤ)*B +
   (36*(0x33a7f0305eef0b6a7f0-0x3398c24ee3aa37e74c6):ℤ)*((A:ℤ)+B)*h:=by
  unfold aaL cfs.dQK nf3 dRD nfU
  norm_num
  ring
 rw[he]
 have H:0≤(36*(0x33a7f0305eef0b6a7f0-0x3398c24ee3aa37e74c6):ℤ)*((A:ℤ)+B)*h:=by positivity
 linarith only[H,(by positivity:0≤12*(A:ℤ)*B)]
theorem nfW(A B:ℕ)(ha:0<A)(hb:0<B)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (hlift:dQC g w t h τ C)(hlo:1097≤h)(hhi:h≤1144)(hC:2*h≤C):
  ∃nh≤h, ∃U,dZU 88021 28892 (altitude 64468 88021 28892 nh) (A-1) (B-1) g w t (2*nh-h) τ C C
   (nfU A B h) U:=by
 obtain⟨_,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hqsmall,hsplit,hroots⟩:=hlift
 have fit:=kRP hlo hhi
 have hshift:131071+(2*nh-h)-2*nh=131071+h-2*h:=by omega
 obtain⟨m₀⟩:=(hsplit 0).agt
 obtain⟨m₁⟩:=(hsplit 1).agt
 let word:I→ L:=fun i=>algebraMap K L (r i)
 have hmax:=(dZ3 64468 88021 28892 hd).trans fit.high
 refine⟨nh,hd,avw Crt word 64468 88021 28892 0 0,fit.low.trans hC,le_rfl,hcap,hmax,?_,?_⟩
 · have hp:nh<K1.p:=by change nh<2130706433;omega
   have hr:=dZT.fuf (by omega:0<nh) hp Dpole Crt word 64468 178276 (131071+(2*nh-h))
    88021 28892 0 0 (A-1) (B-1) 4783 fit.width fit.dZ6 fit.size
    (by rw[hshift];exact fit.start) (by omega)
   rw[hshift] at hr
   refine(nfV A B h ha hb fit.stop).trans (le_trans ?_ hr)
   unfold baw.avW.Mixed.principal
   exact add_le_add (mul_le_mul_of_nonneg_left (dZ4 hd hh 64468 178276 88021 28892 (A-1) (B-1))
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
 obtain⟨ha',⟨hp,h₀⟩,h₁⟩:=hP
 exact mU5 m₀ m₁ ha' (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
  hit (hres z hz) hnode h₀ h₁ hsize (by change nh<2130706433;omega)
  (by change 178276+2*q+2<2130706433;omega) hroots (fit.low.trans hC) hcap (ih.trans_le hmax)
  (Nat.sub_add_cancel ih.le).le (by rw[mul_add,←add_assoc];exact hm)
end baw.avW.Mixed.dQE.kRE
end
end
section
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
section
open Gauss MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
namespace kUp
/-- Clear once at the smaller of the two available vertical degrees. -/
def d4p(d w j δ:ℕ):=min w (d+j+δ)
def width(d w j δ:ℕ):=min (w-2*j+(δ-j)) (d-j+2*δ)
theorem kcl{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w):
  2*j≤d4p d w j δ∧d4p d w j δ-2*j+(δ-j)≤width d w j δ:=by
 unfold d4p width
 omega
def increment(a b:ℕ):Fin 3→ℕ:= ![13,2*a,2*b]
def divisor(a b:ℕ):Fin 3→ℕ:= ![6,a,b]
def af6(d w A B a b:ℕ):Fin 3→ℕ:= ![d+6*w,A+a*w,B+b*w]
theorem size{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w)(A B a b:ℕ)(x:Fin 3):
  af6 d (d4p d w j δ) A B a b x-j*increment a b x+(δ-j)*divisor a b x ≤
   af6 (d-j) (width d w j δ) A B a b x:=by
 obtain⟨hle,hwid⟩:=kcl (δ:=δ) hj hw
 have one (n:ℕ):
   n*d4p d w j δ+(δ-j)*n≤j*(2*n)+n*width d w j δ:=by
  have hm:=Nat.mul_le_mul_left n hwid
  rw[Nat.mul_add,Nat.mul_sub] at hm
  have hs:=Nat.mul_le_mul_left n hle
  rw[mul_comm (δ-j),show j*(2*n)=n*(2*j) by ring]
  omega
 fin_cases x
 · simp[af6,increment,divisor]
   omega
 · simp[af6,increment,divisor]
   have hone:=one a
   have:=Nat.mul_le_mul_left a hle
   rw[show a*(2*j)=j*(2*a) by ring] at this
   omega
 · simp[af6,increment,divisor]
   have hone:=one b
   have:=Nat.mul_le_mul_left b hle
   rw[show b*(2*j)=j*(2*b) by ring] at this
   omega
/-- The two tag coordinates use a single base-p expansion. -/
theorem kcA{A B p:ℕ}(ha:A<p)(x:ℕ)(hb:B<x):
  A+p*B<p*x:=by
 have h:p*(B+1)≤p*x:=Nat.mul_le_mul_left p hb
 rw[Nat.mul_add,mul_one] at h
 omega
theorem agd{n τ C j k m cut:ℕ}(hc:0<C)
  (ht:n<τ*m+C*j)(hk:τ*cut+C*k≤n)(hj:j≤k):
  C*(k-j)<τ*(m-cut):=by
 rw[Nat.mul_sub,Nat.mul_sub]
 have hh:=Nat.mul_le_mul_left C hj
 omega
end kUp
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
section
namespace kUp
variable{L T:V₃}{Q F:R}{d w A B a b j δ U k:ℕ}
def atom(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ):=
 MvPolynomial.X 0^e 0*T^e 1*MvPolynomial.X 1^e 3*MvPolynomial.X 2^e 4*L^(U-(e 1+2*e 2))
def project(L T:V₃)(U:ℕ):R →ₗ[Ω] Polynomial V₃:=
 (MvPolynomial.basisMonomials (Fin 5) Ω).constr Ω fun e=>
  Polynomial.C (atom L T U e)*Polynomial.X^(e 2)
theorem keP(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ)(c:Ω):
  project L T U (monomial e c) =
   Polynomial.C (C c*atom L T U e)*Polynomial.X^(e 2):=by
 have he:monomial e c=c•(monomial e 1:R):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 have h:project L T U (monomial e 1)=Polynomial.C (atom L T U e)*Polynomial.X^(e 2):=by
  simpa only[project,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 5) Ω).constr_basis Ω
    (fun e=>Polynomial.C (atom L T U e)*Polynomial.X^(e 2)) e
 rw[he,map_smul,h,Algebra.smul_def,map_mul,mul_assoc]
 rfl
theorem d4y(L T:V₃)(U:ℕ)(Q:R):
  (project L T U Q).natDegree≤degreeOf 2 Q:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 refine sum_eq_zero fun e he=> ?_
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 have h:e 2<n:=lt_of_le_of_lt (monomial_le_degreeOf 2 he) hn
 split<;>first | rfl | omega
def kg8(a b:ℕ):Fin 3→ℕ:= ![7,a,b]
theorem kb2{e:Fin 5 →₀ ℕ}(c:Ω)(x:Fin 3)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (he:e 0+e 1+e 2≤d)(hw:e 1+2*e 2≤U)(ha:e 3≤A)(hb:e 4≤B):
  degreeOf x (C c*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
 unfold atom
 refine(Nat.add_le_add ((degreeOf_mul_le x _ _).trans (Nat.add_le_add (degreeOf_C _ _).le
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
    (degreeOf_pow_le _ _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (ht x)))))
    (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hl x))))))) (le_refl _)).trans ?_
 · have hmul (n:ℕ):e 1*n+(U-(e 1+2*e 2))*n+e 2*(2*n)=n*U:=by
    rw[show e 2*(2*n)=(2*e 2)*n by ring,←Nat.add_mul,←Nat.add_mul,
     show e 1+(U-(e 1+2*e 2))+2*e 2=U by omega,mul_comm]
   have h₁:=hmul a
   have h₂:=hmul b
   fin_cases x<;>simp[degreeOf_X,divisor,kg8,increment,af6]<;>omega
theorem d4x(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (x:Fin 3)(n:ℕ)
  (hn:(project L T (d4p d w j δ) Q).coeff n≠0):
  degreeOf x ((project L T (d4p d w j δ) Q).coeff n)+n*increment a b x ≤
   af6 d (d4p d w j δ) A B a b x:=by
 let U:=d4p d w j δ
 have formula:(project L T U Q).coeff n =
   ∑e∈Q.support,(project L T U (monomial e (Q.coeff e))).coeff n:=by
  conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 rw[formula] at hn ⊢
 have hterm (e:Fin 5 →₀ ℕ) (he:e∈Q.support):
   degreeOf x (C (Q.coeff e)*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
  obtain⟨h₁,h₂,h₃,h₄⟩:=hq e he
  have hz:=(monomial_le_degreeOf 2 he).trans hk
  exact kb2 _ _ hl ht h₁ (le_min h₂ (by omega)) h₃ h₄
 obtain⟨e,he,he'⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 rw[keP,Polynomial.coeff_C_mul_X_pow] at he'
 have hz:n=e 2:=by split at he'<;>first | contradiction | omega
 have hm:n*increment a b x≤af6 d U A B a b x:=by
  rw[hz]
  exact le_trans (Nat.le_add_left _ _) (hterm _ he)
 refine(Nat.le_sub_iff_add_le hm).mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
 intro f hf
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 split
 · have h:f 2=n:=by omega
   have h':=hterm f hf
   rw[h] at h'
   exact Nat.le_sub_of_add_le h'
 simp
end kUp
end
section
namespace kUp
variable{F Q:R}{L T:V₃}{d w A B j δ U:ℕ}
def kdP(F:R):V₃ →+* Root F:=(AdjoinRoot.of (plane F)).comp η
theorem kdQ[Fact (Irreducible (plane F))](hl:L≠0):kdP F L≠0:=by
 exact(map_ne_zero_iff (AdjoinRoot.of (plane F)) (AdjoinRoot.of (plane F)).injective).mpr
  ((map_ne_zero_iff η (IsFractionRing.injective V₃ Scalar)).mpr hl)
theorem kho(F:R)(i:Fin 5):
  vertical F (MvPolynomial.X i)= ![Polynomial.C (kdP F (MvPolynomial.X 0)),Polynomial.C (AdjoinRoot.root (plane F)),
   Polynomial.X,Polynomial.C (kdP F (MvPolynomial.X 1)),Polynomial.C (kdP F (MvPolynomial.X 2))] i:=by
 by_cases hi:i=2
 · subst i
   change (unpack 2 (MvPolynomial.X 2)).map (residue F)=Polynomial.X
   rw[unpack,aeval_X,if_pos rfl,Polynomial.map_X]
 rw[bcm _ (degreeOf_X_of_ne (Ne.symm hi))]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (MvPolynomial.X i)))=_
 rw[kfh]
 fin_cases i<;>first | rfl | exact False.elim (hi rfl)
theorem khm(F:R)(c:Ω):
  vertical F (C c)=Polynomial.C (kdP F (C c)):=by
 rw[bcm _ (degreeOf_C ..)]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R c)))=_
 rw[plane.commutes]
 change Polynomial.C (AdjoinRoot.of (plane F) (algebraMap Ω Scalar c))=_
 rw[IsScalarTower.algebraMap_apply Ω V₃ Scalar]
 rfl
theorem khn(F:R)(e:Fin 5 →₀ ℕ)(c:Ω):
  vertical F (monomial e c) =
   Polynomial.C (kdP F (C c)*kdP F (MvPolynomial.X 0)^e 0*AdjoinRoot.root (plane F)^e 1 *
    kdP F (MvPolynomial.X 1)^e 3*kdP F (MvPolynomial.X 2)^e 4)*Polynomial.X^e 2:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_five]
 simp only[map_mul,map_pow,kho,khm,Matrix.cons_val_zero,
  Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ]
 ring
private theorem kfP{E:Type} [Field E](l t y:E)(hl:l≠0)(h:l*y=t)
  (r s:ℕ)(hs:r+2*s≤U):
  t^r*l^(U-(r+2*s))=l^U*y^r*((l^2)⁻¹)^s:=by
 have hh:l^U=l^(U-(r+2*s))*l^r*(l^2)^s:=by
  rw[←pow_mul,←pow_add,←pow_add,show U-(r+2*s)+r+2*s=U by omega]
 have hn:=pow_ne_zero s (pow_ne_zero 2 hl)
 rw[←h,hh,mul_pow,inv_pow]
 field_simp
theorem kfB[Fact (Irreducible (plane F))]
  (e:Fin 5 →₀ ℕ)(c:Ω)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T)
  (hu:e 1+2*e 2≤U):
  ((project L T U (monomial e c)).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^U) *
   (vertical F (monomial e c)).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[keP,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
  Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,khn,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
 change Polynomial.C (kdP F (C c*atom L T U e))*Polynomial.X^(e 2)=_
 have key:=kfP _ _ _ (kdQ hl) hr (e 1) (e 2) hu
 rw[atom]
 simp only[map_mul,map_pow,mul_pow]
 have h:=congrArg (Polynomial.C:Root F →+* Polynomial (Root F)) key
 simp only[map_mul,map_pow] at h
 linear_combination Polynomial.C (kdP F (C c))*Polynomial.C (kdP F (MvPolynomial.X 0))^e 0 *
  Polynomial.C (kdP F (MvPolynomial.X 1))^e 3*Polynomial.C (kdP F (MvPolynomial.X 2))^e 4*Polynomial.X^e 2*h
theorem d4z[Fact (Irreducible (plane F))]
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T):
  ((project L T (d4p d w j δ) Q).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^d4p d w j δ) *
   (vertical F Q).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[as_sum Q,map_sum,Polynomial.map_sum,Polynomial.map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
 refine Finset.sum_congr rfl fun e he=>kfB e _ hl hr ?_
 have h:=(hq e he).1
 have hz:=(monomial_le_degreeOf 2 he).trans hk
 exact le_min (hq e he).2.1 (by omega)
end kUp
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace kUp
variable{F Q:R}{L T U W:V₃}{a b:ℕ}
def pull:R →ₐ[Ω] V₃:=
 aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1,MvPolynomial.X 2]
lemma kfD(h₁:degreeOf 1 Q=0)(h₂:degreeOf 2 Q=0):
  rename kb3 (pull Q)=Q:=by
 apply MvPolynomial.hom_congr_vars (f₁:=((rename kb3).comp pull).toRingHom)
  (f₂:=RingHom.id R) (p₁:=Q) _ _ rfl
 · ext c:1
   exact((rename kb3).comp pull).commutes c
 intro i hi _
 have hi':=mem_vars_iff_degreeOf_ne_zero.mp hi
 change rename kb3 (pull (MvPolynomial.X i))=MvPolynomial.X i
 rw[pull,aeval_X]
 fin_cases i
 · exact rename_X _ 0
 · exact(hi' h₁).elim
 · exact(hi' h₂).elim
 · exact rename_X _ 1
 exact rename_X _ 2
theorem kgs(h:d4n Q 7 1 a b):
  ∃L T:V₃,Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T ∧
   (∀x,degreeOf x L≤divisor a b x)∧(∀x,degreeOf x T≤kg8 a b x):=by
 let f:=unpack 1 Q
 let v:=fun i=>pull (f.coeff i)
 have hv (i):rename kb3 (v i)=f.coeff i:=
  kfD (bcf ..) (Nat.eq_zero_of_le_zero ((h.khg (i:=i)).bound.trans (by omega)))
 have hx:f.natDegree≤1:=(bcg ..).trans
  (degreeOf_le_iff.mpr fun e he=>by have:=(h e he).2.1;omega)
 have dim (i:ℕ) (x:Fin 3):degreeOf x (v i)≤(![7-i,a,b]:Fin 3→ℕ) x:=by
  rw[←degreeOf_rename_of_injective aEo,hv,degreeOf_le_iff]
  intro e he
  obtain⟨hd,_,ha,hb⟩:=h.khg (i:=i) e he
  fin_cases x
  · change e 0≤7-i
    omega
  · exact ha
  exact hb
 refine⟨v 1,v 0,?_,dim 1,dim 0⟩
 have hp:=congrArg (Polynomial.eval (MvPolynomial.X (1:Fin 5):R))
  (Polynomial.eq_X_add_C_of_natDegree_le_one hx)
 rw[hv,hv]
 simpa only[f,khh,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_X] using hp
lemma kfM(F:R)(v:V₃):
  residue F (rename kb3 v)=kdP F v:=by
 induction v using MvPolynomial.induction_on with
 | C c=>
  rw[rename_C]
  exact Polynomial.C_injective (by rw[←bcm _ (degreeOf_C ..),khm])
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,map_mul,rename_X]
  congr 1
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X _))=_
  rw[kfh]
  fin_cases i<;>rfl
lemma aCd(z:Fin 5→Ω)(v:V₃):
  aeval z (rename kb3 v)=aeval (d4o z) v:=by
 have h:(aeval z).comp (rename (R:=Ω) kb3)=aeval (d4o z):=by
  ext i:1
  rw[AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
  fin_cases i<;>rfl
 exact DFunLike.congr_fun h v
lemma kfe(v:V₃):pderiv 1 (rename kb3 v)=0:=by
 induction v using MvPolynomial.induction_on with
 | C c=>rw[rename_C,pderiv_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  have h:kb3 i≠1:=by fin_cases i<;>decide
  rw[map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]
lemma kb4(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  pderiv 1 Q=rename kb3 L:=by
 rw[h,map_add,pderiv_mul,pderiv_X_self,kfe,kfe]
 ring
lemma kc5(hp:F∣Q)(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  kdP F L*AdjoinRoot.root (plane F)=kdP F (-T):=by
 have he:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 have hh:=map_dvd (residue F) hp
 rw[he,zero_dvd_iff,h,map_add,map_mul,kfM,kfM] at hh
 rw[map_neg]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 exact eq_neg_of_add_eq_zero_left (by rw[←hx];exact hh)
end kUp
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Flow baE
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace kUp
variable{F:R}{H:Raw}{G:Root F}{L T U W:V₃}{a b:ℕ}
/-- If the lifted plane is L Y₁ + T, its coefficient derivative is U Y₁ + W. -/
def abE(L T U W:V₃):=
 T*L*U+T*L*pderiv 0 T-W*L^2-T^2*pderiv 0 L
lemma kcR(ht:∀x,degreeOf x T≤kg8 a b x)(x:Fin 3):
  degreeOf x (pderiv 0 T)≤divisor a b x:=by
 fin_cases x
 · have h:degreeOf 0 T≤7:=ht 0
   exact(degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_le_sub_right h 1)
 · exact(bb0 1 0 T).trans (ht 1)
 exact(bb0 2 0 T).trans (ht 2)
theorem keY(hl:∀x,degreeOf x L≤divisor a b x)
  (ht:∀x,degreeOf x T≤kg8 a b x)
  (hu:∀x,degreeOf x U≤divisor a b x)(hw:∀x,degreeOf x W≤kg8 a b x)(x:Fin 3):
  degreeOf x (abE L T U W)≤degreeOf x L+increment a b x:=by
 have key:kg8 a b x+divisor a b x=increment a b x:=by
  fin_cases x<;>simp[divisor,kg8,increment,two_mul]
 have hmid (v:V₃) (hv:degreeOf x v≤divisor a b x):
   degreeOf x (T*L*v)≤degreeOf x L+increment a b x:=by
  have hh:=degreeOf_mul_le x T L
  have:=ht x
  exact(degreeOf_mul_le x _ _).trans (by omega)
 refine(degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le
  ((degreeOf_add_le _ _ _).trans (max_le (hmid _ (hu x)) (hmid _ (kcR ht x)))) ?_)) ?_)
 · have h₀:=hl x
   have h₁:=hw x
   have h₂:=degreeOf_pow_le x L 2
   exact(degreeOf_mul_le x _ _).trans (by omega)
 · by_cases h:degreeOf 0 L=0
   · have hz:pderiv 0 L=0:=
      pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
     simp[hz]
   have h₀:=ht x
   have h₁:=degreeOf_pow_le x T 2
   have h₂:=bb0 x 0 L
   have h₃:=degreeOf_pderiv_le_sub_one 0 L
   refine(degreeOf_mul_le x _ _).trans ?_
   fin_cases x<;>simp[kg8,increment] at h₀ h₁ h₂ ⊢<;>omega
lemma kb7(h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  dZ5 H=rename kb3 (2*L):=by
 have he:dZ5 H=2*pderiv 1 (bb4 H):=by
  rw[dZ5,Flow.slope,map_mul,map_ofNat,bb4,pderiv_map]
 rw[he,kb4 h,map_mul,map_ofNat]
theorem keZ[Fact (Irreducible (plane F))]
  (h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T)
  (h':bb4 (kff H)=rename kb3 U*MvPolynomial.X 1+rename kb3 W)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F (-T)):
  kdP F (abE L T U W)= -(kdP F L^2*residue F (d0l H)):=by
 have hd:d0l H=bb4 (kff H)+MvPolynomial.X 1*pderiv 0 (bb4 H):=by
  rw[d0l,aaE,map_add,map_mul,show bb4 (MvPolynomial.X 1)=MvPolynomial.X 1 from map_X ..,
   bb4,pderiv_map]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 have d₀ (v:V₃):pderiv 0 (rename kb3 v)=rename kb3 (pderiv 0 v):=
  pderiv_rename aEo 0 v
 rw[hd,h',h,map_add (pderiv 0),pderiv_mul,d₀,d₀,pderiv_X_of_ne (by decide:(1:Fin 5)≠0)]
 rw[map_neg] at hr
 have he:kdP F T= -(kdP F L*AdjoinRoot.root (plane F)):=by rw[hr,neg_neg]
 simp only[abE,map_mul,map_pow,map_sub,map_add,map_zero,kfM,hx,he]
 ring
structure Data(F:R) [Fact (Irreducible (plane F))] (H:Raw) (G:Root F) (a b:ℕ) (L T den num:V₃):Prop where
 aGe:L≠0
 akE:den≠0
 cop:IsRelPrime den num
 root:kdP F L*AdjoinRoot.root (plane F)=kdP F T
 graph:(kdP F L^2)⁻¹*AdjoinRoot.of (plane F) (η num/η den)=G
 regular:∀z,Regular F (dZ8 H) (dZ5 H) z→aeval (d4o z) den≠0
 d4v:∀x,degreeOf x L≤divisor a b x
 d4F:∀x,degreeOf x T≤kg8 a b x
 d4q:∀x,degreeOf x den≤divisor a b x
 d4w:∀x,degreeOf x num≤degreeOf x den+increment a b x
theorem kfF[Fact (Irreducible (plane F))]
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(hf:F∣bb4 H)(hh:Flow.ajh H 7 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num:=by
 obtain⟨L,T,h,hl,ht⟩:=kgs (kcT hh)
 have h':Flow.ajh (kff H) 7 1 a b:=fun e he=>hh e (kgD _ he)
 obtain⟨U,W,hs,hu,hw⟩:=kgs (kcT h')
 have hr:=kc5 hf h
 have hn:=keZ h hs hr
 have hb:=kb7 h
 have hd:=law.kb8
 rw[hb,kfM] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have ad4:=keY hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (abE L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,kfM] at hbal
   have h₀:kdP F L≠0:=kdQ hL
   have h₁:kdP F den≠0:=kdQ hde
   have h₂:kdP F g≠0:=kdQ hg
   rw[map_div₀]
   change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,aCd,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=ad4 x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega
end kUp
end
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.kUp
set_option backward.isDefEq.respectTransparency false
open Gauss Polynomial abk.Geometry baw.baA
open MvPolynomial (degreeOf)
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
private lemma khi{E:Type} [Field E]{j:ℕ}{v t a b g:E}{Q H:Polynomial E}
  (hv:v≠0)(ht:t≠0)(he:a*t*g=b)
  (hp:C v*Q.comp (C t⁻¹*Polynomial.X)=(C a*Polynomial.X-C b)^j*H):
  (Polynomial.X-C g)^j∣Q:=by
 have h:=congrArg (fun p:Polynomial E=>p.comp (C t*Polynomial.X)) hp
 have hl:C a*(C t*Polynomial.X)-C b=C (a*t)*(Polynomial.X-C g):=by
  rw[←he,map_mul,map_mul]
  ring
 have hm:C t⁻¹*(C t*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
 rw[mul_comp,C_comp,comp_assoc,mul_comp,C_comp,X_comp,hm,comp_X,
  mul_comp,pow_comp,sub_comp,mul_comp,C_comp,X_comp,C_comp,hl,mul_pow] at h
 refine⟨C v⁻¹*C (a*t)^j*H.comp (C t*Polynomial.X),?_⟩
 have hn:C v≠0:=(map_ne_zero_iff _ C_injective).mpr hv
 apply mul_left_cancel₀ hn
 rw[h]
 have hc:C v*C v⁻¹=(1:Polynomial E):=by rw[←map_mul,mul_inv_cancel₀ hv,map_one]
 linear_combination -(Polynomial.X-C g)^j*C (a*t)^j*H.comp (C t*Polynomial.X)*hc
variable{F Q:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B j δ k:ℕ}
theorem Data.divides(g:Data F H G a b L T den num)
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hz:∀i<k,aiS.Graph.jet den num i (project L T (d4p d w j δ) Q)=0):
  (Polynomial.X-C G)^k∣vertical F Q:=by
 obtain⟨M,hM⟩:=aiS.Graph.factor (P:=project L T (d4p d w j δ) Q)
  (j:=k) g.akE g.cop hz
 have hp:=d4z hq hk g.aGe g.root
 simp only[hM,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:kdP F den*kdP F L^2*G=kdP F num:=by
  have hh:=g.graph
  rw[map_div₀] at hh
  change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G at hh
  rw[←hh,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hl),mul_div_cancel₀ _ (kdQ g.akE)]
 exact khi (pow_ne_zero _ hl) (pow_ne_zero _ hl) hc hp.symm
end ahk.Geo.ahm.kUp
end
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
namespace kUp
def d4r(d w A B a b k j:ℕ):=af6 (d-j) (width d w j (k-j)) A B a b
def charge(d w A B a b k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=d4r d w A B a b k j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.slice{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hd:k≤d)(hw:2*k≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*width d w j (k-j)<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(d4r d w A B a b k j 0))≤u j*m j)
  (hcut:∀j≤k,let r:=d4r d w A B a b k j;
           aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+k))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤charge d w A B a b k p s:=by
 let P:=(project L T (min w (d+k))).comp Q
 have hp (v):(P v).natDegree≤k:=(d4y _ _ _ (Q v)).trans (hk v)
 refine kd2 (p:=p) (s:=s) (u:=u) (m:=m) g.akE g.cop P hp (increment a b)
  (af6 d (min w (d+k)) A B a b) (divisor a b) (d4r d w A B a b k)
  g.d4q g.d4w ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero,Nat.zero_add] using
    d4x (j:=0) (δ:=k) (hq v) (by simpa using hk v) g.d4v g.d4F x l
 · intro j hj x
   have h:=size (δ:=k-j) (hj.trans hd) (by omega:2*j≤w) A B a b x
   rw[d4p,add_assoc d j _,Nat.add_sub_of_le hj] at h
   exact h
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+k:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=k) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero] using hjets)
 have hscale:=d4z (j:=0) (δ:=k) (hq v) hk' g.aGe g.root
 simp only[d4p,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.d4A (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) k) hM (hj.trans (le_max_right _ _))
  (hfact j hj) g.akE g.aGe ((hp v).trans (Nat.add_sub_of_le hj).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+k)) g.graph hscale
end kUp
end ahk.Geo.ahm
end
end
section
noncomputable section
namespace ahk.Geo.ahm.kUp
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
structure baG where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 dQS:ℕ
 dQT:ℕ
def dRf(F:R)(A B d₀ w₀:ℕ):baG:=
 ⟨bbh F,bbi F,bbf F,bbg F,A,B,d₀,w₀⟩
def allowed(q:baG)(i j:ℕ)(e:kbU):Prop:=
 e 0+e 1+e 2+q.x*i+j≤q.dQS ∧
 e 1+2*e 2+q.y*i+2*j≤q.dQT ∧
 e 3+q.a*i<q.A∧e 4+q.b*i<q.B
def bin(q:baG)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:baG}{e:kbU}
theorem bbc:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance kb5 (q:baG) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(fyC slots Ω q.dQS q.dQT ![q.A,q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=ba8 slots Ω q.dQS q.dQT ![q.A,q.B])
 intro Q hQ
 rw[ba8,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤q.dQS by omega,show e 1+2*e 2≤q.dQT by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem bcv(hn:Q≠0):
  Q∈bin q i j↔wt (fsQ slots) Q+q.x*i+j≤q.dQS ∧
   wt (fsP slots) Q+q.y*i+2*j≤q.dQT ∧
   degreeOf 3 Q+q.a*i<q.A∧degreeOf 4 Q+q.b*i<q.B:=by
 rw[bbc]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (fsQ slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (fsP slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsQ slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsP slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem d8c(p:baC P F d):
  F*Q∈bin (dRf F A B d₀ w₀) i j↔Q∈bin (dRf F A B d₀ w₀) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[bcv (mul_ne_zero p.prime.ne_zero h),bcv h,wt,wt,
  bcA _ (bcs slots) p.prime.ne_zero h,
  bcA _ (bcr slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[dRf,bbh,bbf,bbg,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end ahk.Geo.ahm.kUp
end
noncomputable section
namespace ahk.Geo.ahm.kUp
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
def bcq(q:baG)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
instance kdr (q:baG) (i j:ℕ):Module.Finite Ω (bcq q i j):=
 Submodule.finiteDimensional_of_le (show bcq q i j≤bin q i 0 from inf_le_left)
theorem bct(hn:Q≠0)(h:Q∈bcq q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:kbU=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem bcp(q:baG)(i j:ℕ)(U:System):
  bcq q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=bct hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem kbW:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem keO(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem anw(q:baG)(i j:ℕ):
  bcq q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact keO (kbW.mpr (bbc.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=bbc.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨keO ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=kbW.mp (by rwa[hd])
 refine⟨_,keO h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end ahk.Geo.ahm.kUp
end
noncomputable section
namespace ahk.Geo.ahm.kUp
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
theorem d4V(p:baC P F d)(hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  bbj U F i≤bin (dRf F A B d₀ w₀) i 0:=by
 induction i with
 | zero=>rwa[d4W]
 | succ i ih=>exact fun _ h=>(d8c p).mp (ih (kgx.mp h))
end ahk.Geo.ahm.kUp
end
noncomputable section
namespace ahk.Geo.ahm.kUp
set_option backward.isDefEq.respectTransparency false
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
def kbO(q:baG)(i j:ℕ):=
 Shelf (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)×Fin (q.A-q.a*i)×Fin (q.B-q.b*i)
instance (q:baG) (i j:ℕ):Fintype (kbO q i j):=by
 unfold kbO;infer_instance
def toShelf(q:baG)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set kbU)):kbO q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · omega
 omega
def ke1(q:baG)(i j:ℕ)(z:kbO q i j): ↥({e | allowed q i j e}:Set kbU):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤q.dQS∧v+2*w+q.y*i+2*j≤q.dQT ∧
  a+q.a*i<q.A∧b+q.b*i<q.B
 dsimp only at hv hu
 omega
def kf2(q:baG)(i j:ℕ):
  ↥({e | allowed q i j e}:Set kbU) ≃ kbO q i j where
 toFun:=toShelf q i j
 invFun:=ke1 q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem d48(q:baG)(i j:ℕ):
  6*finrank Ω (bin q i j)=baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i):=by
 let:=Fintype.ofEquiv _ (kf2 q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (kf2 q i j)]
 unfold kbO
 rw[Fintype.card_prod,kf3,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,bbD]
 ring
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
lemma take_left(S T U:System)(hd:S⊓T= ⊥)(hu:U≤S⊔T):
  ∃Q:U →ₗ[Ω] R, ∀v,Q v∈S∧(v:R)-Q v∈T:=by
 have pick (v:U):∃q:R,q∈S∧(v:R)-q∈T:=by
  obtain⟨q,hq,r,hr,he⟩:=Submodule.mem_sup.mp (hu v.property)
  exact⟨q,hq,by rw[←he,add_sub_cancel_left];exact hr⟩
 choose q hq hr using pick
 have unique (v:U) (r:R) (h:r∈S) (h':(v:R)-r∈T):q v=r:=by
  have hm:q v-r∈S⊓T:=
   ⟨S.sub_mem (hq v) h,by have ha:=T.sub_mem h' (hr v);rw[sub_sub_sub_cancel_left] at ha;exact ha⟩
  rw[hd,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm
 have add (x y:U):q (x+y)=q x+q y:=by
  apply unique _ _ (S.add_mem (hq x) (hq y))
  rw[Submodule.coe_add,add_sub_add_comm]
  exact T.add_mem (hr x) (hr y)
 have smul (c:Ω) (x:U):q (c•x)=c•q x:=by
  apply unique _ _ (S.smul_mem c (hq x))
  rw[Submodule.coe_smul_of_tower,←smul_sub]
  exact T.smul_mem c (hr x)
 exact⟨⟨⟨q,add⟩,smul⟩,fun v=>⟨hq v,hr v⟩⟩
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i:ℕ}
theorem Data.kfA(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  {Q:R}(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤k)
  (hz:project L T (min w (d+k)) Q=0):F∣Q:=by
 have hp:=d4z (j:=0) (δ:=k) hq (by simpa using hk) g.aGe g.root
 simp only[d4p,Nat.add_zero,hz,Polynomial.map_zero] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:=(map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
  (pow_ne_zero (min w (d+k)) hl)
 have he:=(mul_eq_zero.mp hp.symm).resolve_left hc
 have eq:=congrArg (fun f:Polynomial (Root F)=>
  f.comp (Polynomial.C (kdP F L^2)*Polynomial.X)) he
 have hm:Polynomial.C ((kdP F L^2)⁻¹) *
   (Polynomial.C (kdP F L^2)*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
 simp only[Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
  hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
 exact bcl law.prime law.free law.balance.positive eq
lemma d8j{v q:R}{V:System}(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (h:v-q∈times F V):vertical F v=vertical F q:=by
 obtain⟨r,_,hr⟩:=h
 change F*r=v-q at hr
 have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 rw[←sub_eq_zero,←map_sub,←hr,map_mul,bcm _ law.free,hzero,map_zero,zero_mul]
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i j n d₀ w₀:ℕ}
variable{U:System}{P:Ideal R}
theorem Data.d8v(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (S:System)[Module.Finite Ω S][Module.Finite Ω (bbj U F (i+1))]
  (hs:S≤bbj U F i)
  (Q:S →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (he:∀v:S,vertical F (v:R)=vertical F (Q v)):
  let φ:=(project L T (min w (d+k))).comp Q
  finrank Ω S≤finrank Ω (bbj U F (i+1))+finrank Ω (LinearMap.range φ):=by
 let φ:=(project L T (min w (d+k))).comp Q
 have hc:(LinearMap.ker φ).map S.subtype≤times F (bbj U F (i+1)):=by
  rintro _ ⟨v,hv,rfl⟩
  have hz:=g.kfA law (hq v) (hk v) (show φ v=0 from hv)
  have hv₀:vertical F (v:R)=0:=by
   obtain⟨r,hr⟩:=hz
   have hf:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
   rw[he,hr,map_mul,bcm _ law.free,hf,map_zero,zero_mul]
  obtain⟨q,hq'⟩:=bcl law.prime law.free law.balance.positive hv₀
  exact⟨q,kgx.mpr (by rw[←hq'];exact hs v.property),hq'.symm⟩
 have hu:=Submodule.finrank_mono hc
 rw[bcx law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
  S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
 change _≤_+finrank Ω (LinearMap.range φ)
 rw[←φ.finrank_range_add_finrank_ker,add_comm]
 exact Nat.add_le_add_right hu _
theorem kgv(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i j:ℕ)(M:ℚ)
  (ad3:∀(S:System)[Module.Finite Ω S],S≤bbj U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈bcq (dRf F A B d₀ w₀) i j) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (finrank Ω S:ℚ)≤finrank Ω (bbj U F (i+1))+M):
  let q:=dRf F A B d₀ w₀
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=bcq q i j⊔times F V
 let B₀:=bin q i 0
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(d8c l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔bbj U F i≤B₀:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (anw q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (bbj U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (bcq q i j) h₀).trans_eq
  (bcp _ _ _ _)) bot_le
 let S:=T⊓bbj U F i
 obtain⟨Q,hQ⟩:=take_left _ _ S h₇ inf_le_left
 have h₃:=ad3 S inf_le_right Q (fun v=>(hQ v).1) (fun v=>d8j law (hQ v).2)
 rw[h₇,finrank_bot,add_zero,bcx law.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 dsimp only[V] at h₅
 rw[bcx hw] at h₅
 have hdim:finrank Ω (bbj U F i)+finrank Ω (bin q (i+1) j) ≤
   finrank Ω S+finrank Ω (bin q i j):=by
  dsimp only[S,T,B₀,V,q] at *
  omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M
 linarith only[hr,h₃]
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
def baG.depth(q:baG)(i:ℕ):=q.dQS-q.x*i
def baG.agE(q:baG)(i:ℕ):=q.dQT-q.y*i
def baG.left(q:baG)(i:ℕ):=q.A-q.a*i-1
def baG.right(q:baG)(i:ℕ):=q.B-q.b*i-1
def baG.sizes(q:baG)(i k j:ℕ):=
 d4r (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b k j
def aha(q:baG)(i j:ℕ):ℚ:=(finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)
/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row(q:baG) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.agE i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.sizes i k j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i k j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i k j;
  aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def Row.pay(r:Row q i τ t c n p M μ):=
 charge (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b r.k p r.s
lemma d8a{v:R}(hv:v∈bcq q i (k+1)):
  d4n v (q.depth i) (q.agE i) (q.left i) (q.right i)∧degreeOf 2 v≤k:=by
 constructor
 · intro e he
   obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hv.1 e he
   unfold baG.depth baG.agE baG.left baG.right
   omega
 rw[degreeOf_le_iff]
 intro e he
 exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)
theorem Data.step(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v n)
  (r:Row (dRf F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 refine kgv law l hU i (r.k+1) r.pay ?_
 intro S inst hs Q hq hv
 have hd:=fun v=>(d8a (hq v)).1
 have hk:=fun v=>(d8a (hq v)).2
 have hproj:=g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.d8v law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
lemma d4S(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i 0:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 rw[←add_zero (aha _ _ _)]
 refine kgv law l hU i 0 0 ?_
 intro S inst hs Q hq hv
 have hsub:S≤times F (bbj U F (i+1)):=by
  intro f hf
  let v:S:=⟨f,hf⟩
  have h₀:Q v=0:=by
   by_contra hn
   exact Nat.not_lt_zero _ (bct hn (hq v))
  have hh:vertical F f=0:=(hv v).trans (by rw[h₀,map_zero])
  obtain⟨u,hu⟩:=bcl law.prime law.free law.balance.positive hh
  exact⟨u,kgx.mpr (by rw[←hu];exact hs hf),hu.symm⟩
 have h:=Submodule.finrank_mono hsub
 rw[bcx law.prime.ne_zero] at h
 rw[add_zero]
 exact_mod_cast h
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module Finset
open scoped Classical
theorem bco{i j k l:ℕ}(q:baG)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine bbc.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=bbc.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
lemma dZM(q:baG)(i j:ℕ):0≤aha q i j:=
 sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bco q (Nat.le_succ i) le_rfl)))
lemma dQL{q:baG}{i j:ℕ}
  (h:q.dQS<q.x*i+j∨q.dQT<q.y*i+2*j∨q.A≤q.a*i∨q.B≤q.b*i):
  bin q i j= ⊥ := by
 refine le_bot_iff.mp ?_
 intro f hf
 rw[Submodule.mem_bot]
 by_contra hn
 obtain⟨e,he⟩:=support_nonempty.mpr hn
 obtain⟨h₀,h₁,h₂,h₃⟩:=bbc.mp hf e he
 omega
def limit(q:baG)(i:ℕ):=min (q.depth i) (q.agE i/2)
lemma dZL(q:baG)(i k:ℕ)(h:limit q i≤k):aha q i (k+1)=0:=by
 have he:bin q i (k+1)= ⊥ := by
  apply dQL
  unfold limit baG.depth baG.agE at h
  omega
 have he':=le_bot_iff.mp ((bco q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
 rw[aha,he,he',sub_self]
def aNd(a b n j:ℕ)(x:ℚ):ℚ:=
 if a+b*j≤n∧n<a+b*(j+1) then x else 0
lemma dZH{x:ℚ}(hx:0≤x)(a b n j:ℕ):0≤aNd a b n j x:=by
 unfold aNd
 split<;>first | assumption | exact le_rfl
lemma dZI{x:ℚ}(hx:0≤x)(a b N j:ℕ):
  (∑n∈range N,aNd a b n j x)≤b*x:=by
 unfold aNd
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
 have h:=card_le_card (show(range N).filter (fun n=>a+b*j≤n∧n<a+b*(j+1)) ⊆
   Ico (a+b*j) (a+b*(j+1)) from fun n hn=>mem_Ico.mpr (mem_filter.mp hn).2)
 rw[Nat.card_Ico] at h
 rw[Nat.mul_succ] at h ⊢
 omega
def dZz(a b N n:ℕ)(x:ℕ→ℚ):ℚ:= ∑j∈range N,aNd a b n j (x j)
lemma dZB{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b n:ℕ):
  0≤dZz a b N n x:=
 sum_nonneg fun j hj=>dZH (hx j (mem_range.mp hj)) _ _ _ _
lemma dZC{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b H:ℕ):
  (∑n∈range H,dZz a b N n x)≤b * ∑j∈range N,x j:=by
 unfold dZz
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>dZI (hx j (mem_range.mp hj)) a b H j
lemma dZA{a b n j N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)
  (hj:j<N)(hl:a+b*j≤n)(hu:n<a+b*(j+1)):x j≤dZz a b N n x:=by
 have hh:=single_le_sum (f:=fun t=>aNd a b n t (x t))
  (fun t ht=>dZH (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
 exact le_trans (by simp[aNd,hl,hu]) hh
def khj(q:baG)(i a c n:ℕ):=
 aNd 0 a n 0 (aha q i 0)+dZz a c (limit q i) n (fun j=>aha q i (j+1))
lemma a4b{q:baG}{i a c n:ℕ}(h:n<a):
  aha q i 0≤khj q i a c n:=by
 unfold khj
 have h₁:=dZB (N:=limit q i) (x:=fun j=>aha q i (j+1))
  (fun _ _=>dZM _ _ _) a c n
 exact le_add_of_le_of_nonneg (by simp[aNd,h]) h₁
lemma hLi{q:baG}{i a c n:ℕ}(hc:0<c)(h:a≤n):
  aha q i (min (limit q i) ((n-a)/c)+1)≤khj q i a c n:=by
 unfold khj
 refine le_add_of_nonneg_of_le (dZH (dZM ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,dZL q i _ le_rfl]
   exact dZB (fun _ _=>dZM _ _ _) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine dZA (fun _ _=>dZM _ _ _) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
def start(i τ t cut:ℕ):=t*i+τ*cut
def residual(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1),dZz (start i τ t cut+c*j) τ R₀ n (B j)
structure dQG(q:baG) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:Row q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def aas(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 khj q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B
theorem Data.level(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,aas (dRf F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((d4V l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (bbj U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[d4W,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold aas
 by_cases h:n<start i τ t cut
 · refine(d4S law l hU i).trans (le_add_of_le_of_nonneg (a4b h) ?_)
   exact sum_nonneg fun j hj=>
    dZB (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact hLi hc₀ (le_of_not_gt h)
end
section
def dZJ(q:baG)(i j:ℕ):=(finrank Ω (bin q i j):ℚ)
def volume(q:baG)(i R₀:ℕ)(b:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1), ∑m∈range R₀,b j m
lemma kbX{q:baG}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (pr:dQG q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,aas q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*aha q i 0 +
   c*(∑j∈range (limit q 0),aha q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit baG.depth baG.agE;omega
 unfold aas khj residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (dZI (dZM ..) ..) ?_) ?_
 · refine(dZC (x:=fun j=>aha q i (j+1)) (N:=limit q i)
    (fun _ _=>dZM ..) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun _ _ _=>dZM ..)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  dZC (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
lemma tail_sum(q:baG)(I₀ j:ℕ):
  ∑i∈range I₀,aha q i j≤dZJ q 0 j:=by
 change (∑i∈range I₀,(dZJ q i j-dZJ q (i+1) j))≤_
 rw[sum_range_sub']
 exact sub_le_self _ (Nat.cast_nonneg _)
lemma dZO(q:baG)(I₀:ℕ):
  ∑i∈range I₀,(i:ℚ)*aha q i 0≤ ∑i∈range I₀,dZJ q (i+1) 0:=by
 let f:=fun i=>dZJ q i 0
 have h: ∑i∈range I₀,(i:ℚ)*aha q i 0 =
   ∑i∈range I₀,((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)):=by
  apply sum_congr rfl
  intro i _
  change (i:ℚ)*(f i-f (i+1))=_
  push_cast
  ring
 rw[h,sum_add_distrib,sum_range_sub' (fun i=>(i:ℚ)*f i),Nat.cast_zero,zero_mul]
 exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
def aav(q:baG)(τ t c cut I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℚ):=
 t*(∑i∈range I₀,dZJ q (i+1) 0)+(τ:ℚ)*cut*dZJ q 0 0 +
 c*(∑j∈range (limit q 0),dZJ q 0 (j+1))+τ * ∑i∈range I₀,volume q i R₀ (b i)
lemma kcg{q:baG}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (pr:∀i<I₀,dQG q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,aas q i τ t c cut R₀ n (b i)) ≤
   aav q τ t c cut I₀ R₀ b:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>kbX (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold aav start
 simp only[Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (dZO ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)
theorem total{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)(graph:bay P F H)
  (hx:bbh F=7)(hy:bbi F=1)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b:=by
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g⟩:=kfF law graph.dS9 h
 refine le_trans (sum_le_sum ?_) (kcg hpay H₀)
 intro n _
 exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
end
end ahk.Geo.ahm.kUp
end
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{d:ℕ}{F Q J D N:R}{G:Root F}
variable{g:a5j}{s:K}{t Γ:Finset K}{h:ℕ}
variable{H:Raw}
/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem kUr(q:baC P F d)(p:bay P F H)(h:dQI P)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hx:bbh F=7)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤8*(bbf F+bb9*bbg F)∧degreeOf 1 f≤51 ∧
   ∀z:Fin 5→Ω,z 4=z 3^bb9→aeval z F=0→aeval z (dZ8 H)=0 →
    ¬Smooth F (dZ8 H) (dZ5 H) z→f∈afE ![z 3,z 0] 1:=by
 have hn:pderiv 3 F≠0:=by
  apply pderiv_ne_zero_of_natCast_ne_zero
  change (bbf F:Ω)≠0
  rw[Ne,CharP.cast_eq_zero_iff Ω bb9]
  exact fun hz=>(show bbf F<bb9 by unfold bb9;omega).not_ge (Nat.le_of_dvd ha hz)
 have hp:¬ F∣kc8 F (d0l H) (dZ5 H)*pderiv 3 F:=by
  intro hh
  have:=(l.prime.dvd_or_dvd hh).resolve_left (kdb q p h l)
  exact(kfc hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
 have he:=kdp l.kda (kcQ l.free 3)
 have hd:=l.kc9.mul ((kcS l.free).partial 3)
 rw[hx,hy] at hd
 obtain⟨f,hf,hb,ho⟩:=kep l.prime l.free l.balance.positive l.balance.ordered
  he hp hd (by decide)
 have h₁:degreeOf 1 f≤8*bbf F:=(hb 1).trans_eq (by
  simp[gxn,hy];ring)
 have h₂:degreeOf 2 f≤8*bbg F:=(hb 2).trans_eq (by
  simp[gxn,hy];ring)
 obtain⟨h₀,hh,hy'⟩:=kcx hf (h₁.trans_lt (show 8*bbf F<bb9 by unfold bb9;omega))
 refine⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
 · simp[gxn,hx,hy]
 intro z hz hx' hj he'
 apply kcz hz (ho z hx' ?_)
 rw[map_mul]
 by_cases hreg:Regular F (dZ8 H) (dZ5 H) z
 · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
 exact mul_eq_zero_of_left (kdc p l hx' hj hreg) _
theorem kUs{μ:ℚ}(agx:dQF (pair g s) t μ)
  (hμ:0≤μ)(hr:μ*51≤1/100)
  (hs:Γ⊆t)(q:baC P F d)(p:bay P F H)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)(asH:dQI P)
  (on₀:On g s P Γ)(nz:∀z∈Γ, ¬Smooth F (dZ8 H) (dZ5 H) (point g s z))
  (hx:bbh F=7)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000)(hb:0<bbg F):
  (Γ.card:ℚ)≤5000*bb9*bbg F:=by
 obtain⟨f,hf,he,hd,hz⟩:=kUr q p asH l hx hy ha ha'
 have hc:=kfK (d:=51) (m:=1) (e:=8*(bbf F+bb9*bbg F))
  (u:=1/100) (pair_injective g s).injOn (d0f agx hs) hμ (by decide) (by norm_num)
  (by simpa using hr) hf he hd
  (fun z he=>hz _ (d0g g s z) (on₀ z he F q.mem) (on₀ z he (dZ8 H) p.graph.law) (nz z he))
 have hu:cost (1/100)≤9:=by norm_num[cost]
 have hk:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show(0:ℚ)≤51 by norm_num))
  (show(0:ℚ)≤8*((bbf F:ℚ)+bb9*bbg F) by positivity)
 have ha₁:(bbf F:ℚ)≤11000:=by exact_mod_cast ha'
 have hb₁:1≤(bbg F:ℚ):=by exact_mod_cast hb
 push_cast at hc
 norm_num[bb9] at hk hc ⊢
 linarith only[hk,hc,ha₁,hb₁]
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.kUp
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=7)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*51≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,dZ2 (dZ9 τ t c) (point g s z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut bb9 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨G,law⟩:=bbb l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 let ok (z:K):=Smooth F (dZ8 H) (dZ5 H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=kUs hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law asH (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤5000*bb9*bbg F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (dZ8 H) (dZ5 H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=bb9) law l graph hx hy
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>d0g g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (d0f hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end ahk.Geo.ahm.kUp
end
end
section
namespace ahk.Geo.ahm.kUp
structure Page where
 D:ℕ
 W:ℕ
 B:ℕ
 lo:ℕ
 hi:ℕ
 M:ℕ
 top:ℕ
 τ:ℕ
 c:ℕ
 cut:ℕ
 step:ℕ
 di:ℕ
 dj:ℕ
 stop:ℕ
namespace Page
def aPM:ℕ:=0xb7abc627050305adf14a3d9e40000000000
def kcV(x y:ℕ):=(x+y-1)/y
def kgt(a:Page)(D T m l:ℕ):Bool:=
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  ((decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)) ||
   decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)))
def anp(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-7*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+6*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 if kgt a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else aPM
/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z aE7:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else
  let u:=w%8
  if u=7 then w/8 else
   (w/8)*2048+(if u=6 then 0 else 2*(z%2048)+1-aE7-u)
def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
  let cap:=min (a.D-7*i) ((a.W-i)/2)-j
  if z=1 then anp a i j m cap 0
  else
   let δ:=min cap ((a.τ*(m+a.step)-1)/a.c)
   a.step*anp a i j m δ (z%2048)+scan a i j n (m+a.step) (advance z aE7) (z%2048)
def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-7*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-7*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs
/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive d06(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   d06 a i j v
 | append {i j k u v:ℕ} (l:d06 a i j u) (r:d06 a j k v):d06 a i k (u+v)
end Page
end ahk.Geo.ahm.kUp
end
section
noncomputable section
namespace baw.avW.Mixed
set_option backward.isDefEq.respectTransparency false
open baw.baA ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.kUp
open dRp.dRn dRo.dRq
open dZX.dZY (dZ1)
open K1 (I K p)
open a6C (L)
open abk.a5m abk.a5m.Orbit
open abk.Geometry MvPolynomial Module Finset
open scoped Classical
variable{A B h i D₀ W₀ H₀ τ C₀ C₁:ℕ}{U:Submodule L dZ1}{R₀:ℤ}
variable{g:a5j}{w:K}{t:Finset K}
set_option maxHeartbeats 250000 in
private lemma kWm{F:R}{e:kbU}(ha:0<A)(hb:0<B)
  (hc:e∈box slots D₀ W₀ ![A-1,B-1]):
  kUp.allowed (kUp.dRf F A B D₀ W₀) 0 0 e:=by
 have ha':e 3≤A-1:=hc.2.2 0
 have hb':e 4≤B-1:=hc.2.2 1
 exact⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
  lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩
set_option maxHeartbeats 250000 in
theorem kUq(F:R)(ha:0<A)(hb:0<B):
  aLv g w t A B D₀ W₀ τ C₀ C₁ i≤kUp.bin (kUp.dRf F A B D₀ W₀) 0 0:=by
 apply le_trans (kev D₀ W₀ slots ![A-1,B-1] (f2w g w t) (dZ9 τ C₀ C₁) (i+1))
 apply restrictSupport_mono
 intro e he
 exact kWm (F:=F) ha hb he
end baw.avW.Mixed
end
noncomputable section
namespace ahk.Geo.ahm.kUp
set_option backward.isDefEq.respectTransparency false
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
section
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:baG}
/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def aiT(μ:ℚ)(d e m M:ℕ)(pay:ℚ):Prop:=
 ∃u s:ℚ,0≤u∧u<1∧μ*((1-s^2)*d)≤u*m ∧
  aiS.aiR d e m s (cost u) M u∧ticket d e s≤pay
structure Table(q:baG) (i τ c cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 agx:∀j k m:ℕ,j≤k→k≤limit q i→c*(k-j)<τ*(m+1) →
  let r:=q.sizes i k j
  r 1<p∧aiT μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)
lemma kfs(hc:0<c)(hu:0<τ)(hx:start i τ t cut≤n)
  (hj:j≤ min (limit q i) ((n-start i τ t cut)/c)):
  let k:=min (limit q i) ((n-start i τ t cut)/c)
  let m:=(n-(start i τ t cut+c*j))/τ
  start i τ t cut+c*j+τ*m≤n∧n<start i τ t cut+c*j+τ*(m+1) ∧
   c*(k-j)<τ*(m+1)∧t*i+c*j+τ*(cut+m+1-1)<n+1:=by
 intro k m
 have hk:c*k≤n-start i τ t cut:=by
  rw[mul_comm];exact(Nat.le_div_iff_mul_le hc).mp (min_le_right _ _)
 have hj':c*j≤c*k:=Nat.mul_le_mul_left _ hj
 have hm:τ*m≤n-(start i τ t cut+c*j):=Nat.mul_div_le _ _
 have hm':n-(start i τ t cut+c*j)<τ*(m+1):=by
  rw[mul_comm τ (m+1)];exact(Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
 rw[Nat.mul_sub,Nat.add_sub_cancel,Nat.mul_add τ cut m]
 unfold start at *
 omega
theorem Table.dQ5{b:ℕ→ℕ→ℚ}(tab:Table q i τ c cut bb9 M R₀ μ b)
  (hc:0<c)(hu:0<τ)(hw:q.dQT<bb9)(t:ℕ):
  dQG q i τ t c cut bb9 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=kfs (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.agx j k (m j) hj hk (hh j hj).2.2.1
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold aiT at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.agE i:=by unfold limit at hk;omega
 let row:Row q i τ t c (n+1) bb9 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>d4K
   (by unfold baG.agE at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold Row.pay charge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>dZB (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact dZA hn' h (hh j hj').1 (hh j hj').2.1
 exact dZB hn' _ _ _
end
section
variable{μ μ' u s v z x y:ℚ}{D E M d e m n p:ℕ}
/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma kcE{a b L m n:ℚ}(ha:0≤a)(hL:0≤L)(hm:0< m)
  (hmn:m≤n)(hc:a+m*b<L*m^2):a+n*b<L*n^2:=by
 have hb:b<L*m:=by
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only[ha,hc]
 have ht:=mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
 have hn:=mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
 linarith only[ht,hn,hc]
structure a4y(μ:ℚ) (D E m M:ℕ) (v u s z:ℚ):Prop where
 positive:0< m
 lo:0≤ s
 hi:s≤1
 start:0≤u
 stop:u<1
 kcI:cost u≤z
 small:μ*((1-s^2)*D)≤u*m
 test:((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2 ∨
  (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2) ∨
  (u≤17/250∧0<s ∧
   (D:ℚ)*E*aiS.aiU.factor s+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2)
 pay:ticket D E s≤v
lemma a4y.apply(a:a4y μ D E m M v u s z)(hn:m≤n)(hd:d≤D)(he:e≤E)
  (h0:0≤μ')(hμ:μ'≤μ):aiT μ' d e n M v:=by
 have hμ₀:=h0.trans hμ
 have hx:=a.lo
 have hy:=a.hi
 have hu:=a.start
 have hw:0≤1-s:=sub_nonneg.mpr hy
 have hw':0≤1-s^2:=by nlinarith
 have hz:0≤cost u:=le_trans (by norm_num:(0:ℚ)≤89/10) (le_max_left _ _)
 have hz':=hz.trans a.kcI
 have hn':(m:ℚ)≤n:=Nat.cast_le.mpr hn
 have hd':(d:ℚ)≤D:=Nat.cast_le.mpr hd
 have he':(e:ℚ)≤E:=Nat.cast_le.mpr he
 refine⟨u,s,hu,a.stop,?_,?_,?_⟩
 · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
   gcongr
 · have:=a.kcI
   rcases a.test with (old|dXF)|⟨hsmall,hpos,cut⟩
   · left
     left
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' old)
     gcongr
   · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at dXF
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' dXF)
     gcongr
   · refine Or.inr ⟨hsmall,hpos,hy,Or.inl ?_⟩
     have hf:0≤aiS.aiU.factor s:=mul_nonneg hw (by nlinarith [sq_nonneg s])
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' cut)
     gcongr
 · apply le_trans _ a.pay
   unfold ticket
   split
   · exact le_rfl
   gcongr
end
section
variable{D T m M p h l q K:ℕ}
def rate(p h:ℕ):ℚ:=((10002+bee h:ℚ)*1000)/(129*p)
def units(D T l:ℕ):ℕ:=
 if l=0 then 0 else D*T*l*l+(T+1)*1024^2
/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure apZ(D T m M p h l q K:ℕ):Prop where
 positive:0< m
 power:D<p
 angle:l≤1024
 distance:q<10000
 floor:8900≤K
 ceil:10000*(4000*10000+4001*(10000-q))≤K*(10000-q)^2
 small:(10002+bee h)*1000*D*(1024^2-l^2)*10000≤q*129*p*m*1024^2
 test:(D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2<M*m*m*1000*1024^2 ∨
  D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2<M*m*m*1000*1024^2) ∨
  (q≤680∧0<l ∧
   D*T*(1024-l)*(8900*1024^2+1000*l^2)+3*((T+1)*m*1000*1024^2)*1024 <
    M*m*m*1000*1024^2*1024+D*T*(1024-l)*(5200*l*1024))
lemma apZ.kcI(a:apZ D T m M p h l q K):
  cost (q/10000)≤(K:ℚ)/1000:=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hf:(8900:ℚ)≤K:=by exact_mod_cast a.floor
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr a.ceil
 push_cast [Nat.cast_sub a.distance.le] at hc
 have hh:0<1-(q:ℚ)/10000:=by linarith
 unfold cost
 refine max_le (by linarith) ?_
 field_simp
 linarith only[hc]
lemma apZ.kga(a:apZ D T m M p h l q K):
  rate p h*((1-((l:ℚ)/1024)^2)*D)≤(q:ℚ)/10000*m:=by
 have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr a.small
 have hs:l^2≤1048576:=Nat.pow_le_pow_left a.angle 2
 push_cast [Nat.cast_sub hs] at hh
 unfold rate
 field_simp
 linarith only[hh]
lemma apZ.khv(a:apZ D T m M p h l q K):
  a4y (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000):=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hD:(D:ℚ)+1≤p:=by exact_mod_cast a.power
 have hl:(l:ℚ)≤1024:=by exact_mod_cast a.angle
 refine⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.kcI,a.kga,?_,?_⟩
 · have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
   have h₂:=mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) m)
   rcases a.test with (ht|ht)|⟨hu,hs,ht⟩
   · left
     left
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · left
     right
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · have hq:(q:ℚ)≤680:=by exact_mod_cast hu
     have hs':(0:ℚ)<l:=by exact_mod_cast hs
     refine Or.inr ⟨by linarith,by positivity,?_⟩
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     unfold aiS.aiU.factor
     push_cast
     linarith only[h₁,h₂]
 · unfold ticket units
   by_cases h:l=0
   · simp[h]
   simp only[div_eq_zero_iff,Nat.cast_eq_zero,h,false_or,OfNat.ofNat_ne_zero,ite_false]
   push_cast
   linarith only[hD]
end
section
variable{i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g:ℕ}{q:baG}
/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift(τ₀ c₀ m:ℕ):=(τ₀*(m+1)-1)/c₀
def aL8(q:baG)(i j δ:ℕ):=
 width (q.depth i) (q.agE i) j (min (limit q i-j) δ)
def kgE(B lo hi i g:ℕ):=
 B+hi*(g-i)-lo*(i-g)
def kdS(q:baG)(i j δ:ℕ):=q.depth i-j+6*aL8 q i j δ
theorem shift_le(hratio:τ*c₀≤τ₀*c)(hc:0<c)(h₀:0<c₀)
  (ht:c*(k-j)<τ*(m+1)):k-j≤ shift τ₀ c₀ m:=by
 unfold shift
 apply(Nat.le_div_iff_mul_le h₀).mpr
 have hx:=Nat.mul_lt_mul_of_pos_right ht h₀
 have hy:=Nat.mul_le_mul_right (m+1) hratio
 have hz:(k-j)*c₀<τ₀*(m+1):=by
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only[hx,hy]
 omega
theorem kgF{B:ℕ}(hl:lo≤b)(hu:b≤hi)(hi₀:i₀≤ i)
  (hB:b*i<B)(hg:g≤δ):
  B-b*i-1+b*g+1≤kgE B lo hi i₀ δ:=by
 have h₁:=Nat.mul_le_mul_left b hi₀
 have h₂:=Nat.mul_le_mul_left b hg
 have hB':B-b*i-1+(b*i+1)=B:=by
  rw[Nat.sub_sub,Nat.sub_add_cancel hB]
 unfold kgE
 by_cases h:i₀≤δ
 · have hh:=Nat.mul_le_mul_right (δ-i₀) hu
   rw[Nat.mul_sub] at hh
   rw[Nat.sub_eq_zero_of_le h,mul_zero]
   omega
 · have hh:=Nat.mul_le_mul_right (i₀-δ) hl
   have hx:=Nat.mul_le_mul_left b (by omega:δ≤ i₀)
   rw[Nat.mul_sub b] at hh
   rw[Nat.sub_eq_zero_of_le (by omega:δ≤ i₀),mul_zero,add_zero]
   apply Nat.le_sub_of_add_le
   omega
private lemma kgw{a b c d:ℕ}(h:a≤b)(k:c≤d):a-d≤b-c:=by omega
theorem kf8(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j)(hk:k≤limit q i)(hδ:k-j≤δ):
  let r:=q.sizes i k j
  r 1<p∧r 0≤kdS q i₀ j₀ δ∧r 1+p*r 2≤p*kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ):=by
 have hw:q.agE i≤q.agE i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
 let g:=width (q.depth i) (q.agE i) j (k-j)
 have hlim:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hk':k≤limit q i₀:=hk.trans hlim
 have hle:k-j≤ min (limit q i₀-j₀) δ:=le_min (kgw hk' hj₀) hδ
 have hg:g≤aL8 q i₀ j₀ δ:=by
  unfold g aL8 width
  exact min_le_min
   (Nat.add_le_add (kgw hw (Nat.mul_le_mul_left _ hj₀)) (kgw hle hj₀))
   (Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hle))
 have hg':g≤q.dQT+q.dQT/2:=by
  have hw':q.agE i≤q.dQT:=Nat.sub_le _ _
  have hk'':k≤q.dQT/2:=(le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
  exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
   ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=kgF hl hu hi₀ hb hg
 have hr:q.left i+q.a*g<p:=by unfold baG.left;omega
 change q.left i+q.a*g<p∧q.depth i-j+6*g≤kdS q i₀ j₀ δ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,?_,?_⟩
 · exact Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hg)
 refine le_trans ?_ (Nat.mul_le_mul_left p ht)
 rw[Nat.mul_succ]
 unfold baG.right
 omega
end
section
variable{i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h:ℕ}{q:baG}{μ:ℚ}
def dQ8(p x:ℕ):ℚ:=(p:ℚ)*x/1024^2
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers(q:baG)(lo hi τ₀ c₀ cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ δ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  (shift τ₀ c₀ m≤δ∨limit q i₀-j₀≤δ) ∧
  let d:=kdS q i₀ j₀ δ
  let e:=kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ)
  apZ d e (cut+m₀+1) M p h l u K∧units d e l≤v
theorem dQ4(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hc₀:0<c₀)(hc:0<c)(ht:τ*c₀≤τ₀*c)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i τ c cut p (p*M) R₀ μ (fun j m=>dQ8 p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold dQ8;positivity,?_⟩
 intro j k m hj hk ad3
 obtain⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩:=hcell j (hj.trans hk) m
 have hs:k-j≤δ:=by
  rcases hδ with hδ|hδ
  · exact(shift_le ht hc hc₀ ad3).trans hδ
  · have hd:q.depth i≤q.depth i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
    have hw:q.agE i≤q.agE i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
    have hx:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
    omega
 obtain⟨hA,hD,hE⟩:=kf8 hl hu ha ha' hb hi₀ hj₀ hk hs
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.khv.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,dQ8] using h₂
 simpa[hh] using h₂
end
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical
variable{q:baG}{i j p I₀ R₀ τ t c cut:ℕ}
def dQO(q:baG)(i j:ℕ):=
 baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def dQW(q:baG)(I₀:ℕ):= ∑i∈range I₀,dQO q (i+1) 0
def dRd(q:baG):= ∑j∈range (limit q 0),dQO q 0 (j+1)
def kgy(q:baG)(I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 ∑i∈range I₀, ∑j∈range (limit q i+1), ∑m∈range R₀,b i j m
def dQ9(q:baG)(τ t c cut p I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 1024^2*(t*dQW q I₀+τ*cut*dQO q 0 0+c*dRd q)+6*τ*p*kgy q I₀ R₀ b
lemma hHY(q:baG)(i j:ℕ):(dQO q i j:ℚ)=6*dZJ q i j:=by
 unfold dQO dZJ
 rw[←d48];push_cast;rfl
lemma aqa(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(I₀ R₀ p:ℕ):
  (p:ℚ)*kgy q I₀ R₀ b =
   1024^2 * ∑i∈range I₀,volume q i R₀ (fun j m=>dQ8 p (b i j m)):=by
 unfold kgy volume dQ8
 push_cast
 simp only[Finset.mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun m _=> ?_
 ring
lemma kgq(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(τ t c cut p I₀ R₀:ℕ):
  (dQ9 q τ t c cut p I₀ R₀ b:ℚ) =
  6*1024^2*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m)):=by
 have h₁:(dQW q I₀:ℚ)=6*∑i∈range I₀,dZJ q (i+1) 0:=by
  unfold dQW
  simp only[Nat.cast_sum,hHY,mul_sum]
 have h₂:(dRd q:ℚ)=6*∑j∈range (limit q 0),dZJ q 0 (j+1):=by
  unfold dRd
  simp only[Nat.cast_sum,hHY,mul_sum]
 unfold dQ9 aav
 push_cast
 rw[h₁,h₂,hHY]
 linear_combination 6*(τ:ℚ)*aqa b q I₀ R₀ p
lemma bhu{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(dQ9 q τ t c cut p I₀ R₀ b:ℤ)<6*1024^2*R):
  36*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m))<(R:ℚ):=by
 have hh:36*(dQ9 q τ t c cut p I₀ R₀ b:ℚ)<6*1024^2*(R:ℚ):=by exact_mod_cast h
 rw[kgq] at hh
 linarith only[hh]
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
structure dQH(q:baG) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<7*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+5000*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h
end
end ahk.Geo.ahm.kUp
end
noncomputable section
namespace ahk.Geo.ahm.kUp.Page
set_option backward.isDefEq.respectTransparency false
section
open baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:baG}{D T m l i j i₀ j₀ n δ:ℕ}
theorem kcW(x y:ℕ)(hy:0<y):x≤kcV x y*y:=by
 unfold kcV
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega
theorem kgu(hm:0< m)(ht:a.kgt D T m l=true):
  ∃q K:ℕ,apZ D T m a.M bb9 a.top l q K:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 simp only[kgt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (kcW _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=kcW ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000)
    (129*2130706433*m*1024^2) (by positivity)
   change _≤q*129*2130706433*m*1024^2
   simpa only[q,mul_assoc] using hx
 · rcases ht with (h|h)|h
   · exact Or.inl (Or.inl h)
   · left
     right
     change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2)<a.M*m*m*1000*1024^2 at h
     linarith only[h]
   · exact Or.inr h
structure Matches(a:Page) (q:baG):Prop where
 hDX:q.x=7
 linear:q.y=1
 total:q.dQS=a.D
 agE:q.dQT=a.W
 tags:q.B=a.B
def cap(a:Page)(i:ℕ):=min (a.D-7*i) ((a.W-i)/2)
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,baG.depth,baG.agE,h.hDX,h.linear,h.total,h.agE,one_mul]
def kfd(a:Page)(q:baG)(i j n v:ℕ):=
 Covers q a.lo a.hi a.τ a.c a.cut bb9 a.M a.top i j n v
theorem kf9(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (hd:δ≤a.cap i₀-j₀)(hd':shift a.τ a.c n≤δ∨a.cap i₀-j₀≤δ)
  (ht:a.anp i₀ j₀ m δ l<aPM):
  a.kfd q i j n (a.anp i₀ j₀ m δ l):=by
 let x:=a.D-7*i₀-j₀
 let y:=a.W-i₀-2*j₀
 let g:=min (y+(δ-j₀)) (x+2*δ)
 let D:=x+6*g
 let T:=a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
 have hx:aL8 q i₀ j₀ δ=g:=by
  simp only[aL8,h.max,min_eq_right hd,width,baG.agE,baG.depth,h.total,h.agE,h.hDX,h.linear,one_mul]
  rfl
 have hy:kdS q i₀ j₀ δ=D:=by rw[kdS,hx,baG.depth,h.total,h.hDX]
 have hz:kgE q.B a.lo a.hi i₀ (aL8 q i₀ j₀ δ)=T:=by rw[hx,h.tags];rfl
 have ht':a.kgt D T (a.cut+m+1) l=true:=by
  change (if a.kgt D T (a.cut+m+1) l then units D T l else aPM)<aPM at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl aPM) ht)
 obtain⟨u,K,hs⟩:=kgu (Nat.succ_pos _) ht'
 refine⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw[h.max];exact hd',?_⟩
 dsimp only
 rw[hy,hz]
 refine⟨hs,?_⟩
 change units D T l≤ if a.kgt D T (a.cut+m+1) l then units D T l else aPM
 rw[ite_eq_left ht']
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:baG}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def gaW(a:Page)(q:baG)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.kfd q i j k (if k<a.length then b k else 0)
theorem kfd.mono(h:a.kfd q i j n u)(hu:u≤v):a.kfd q i j n v:=by
 obtain⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩:=h
 exact⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩
theorem gaW.extend(h:a.gaW q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.kfd q i j k u):
  a.gaW q i j m (a.step*u+v):=by
 obtain⟨b,hb,hd⟩:=h
 let r:=fun k=>if k∈Ico m (m+a.step) then u else 0
 refine⟨fun k=>r k+b k,?_,?_⟩
 · rw[sum_add_distrib]
   refine Nat.add_le_add ?_ hb
   unfold r
   rw[←sum_filter]
   have hx:(range a.length).filter (fun k=>k∈Ico m (m+a.step))=Ico m (m+a.step):=by
    ext k
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   rw[hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
 intro k hk
 by_cases h:k< m+a.step
 · rw[ite_eq_left (h.trans_le hm)]
   apply(hs k hk h).mono
   dsimp only[r]
   rw[ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
   omega
 refine(hd k (by omega)).mono ?_
 split
 · exact Nat.le_add_left _ _
 · exact le_rfl
theorem aSh(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z aE7:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z aE7<aPM):
  a.gaW q i j m (a.scan i₀ j₀ f m z aE7):=by
 induction f generalizing m z aE7 with
 | zero=>rw[scan] at ht;exact False.elim ((lt_irrefl _) ht)
 | succ f ih=>
  let t:=a.cap i₀-j₀
  let δ:=min t ((a.τ*(m+a.step)-1)/a.c)
  rw[scan] at ht ⊢
  by_cases hz:z=1
  · simp only[hz,ite_true] at ht ⊢
    refine⟨fun _=>0,by simp,?_⟩
    intro k hk
    simp only[ite_self]
    have hy:=kf9 h hi hj hk (le_rfl:t≤a.cap i₀-j₀) (Or.inr le_rfl) ht
    have he:a.anp i₀ j₀ m t 0=0:=by
     change a.anp i₀ j₀ m t 0<aPM at ht
     simp only[anp,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.anp i₀ j₀ m δ (z%2048)<aPM:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine gaW.extend (ih (m+a.step) (advance z aE7) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    intro k hk hk'
    refine kf9 h hi hj hk (min_le_left _ _) ?_ hs
    have hh:shift a.τ a.c k≤(a.τ*(m+a.step)-1)/a.c:=
     Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
    unfold cap
    omega
end
section
variable{a:Page}{q:baG}{i j x m v:ℕ}
def least(a:Page)(q:baG)(i j:ℕ):=
 sInf {v | a.gaW q i j 0 v∨aPM≤v}
theorem kd8(h:a.least q i j<aPM):a.gaW q i j 0 (a.least q i j):=by
 have hne:{v | a.gaW q i j 0 v∨aPM≤v}.Nonempty:=⟨aPM,Or.inr le_rfl⟩
 exact(show a.gaW q i j 0 (a.least q i j)∨aPM≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge
theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<aPM
 · exact Or.inl (aSh h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)
theorem kgH{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
  (h:∀y,j≤y→f y≤w):
  ∑y∈Ico j n,f y≤w*min r (u-j) + ∑y∈Ico (j+r) n,f y:=by
 by_cases hj:j≤n
 · let b:=min (j+r) n
   have hb:j≤b:=le_min (Nat.le_add_right _ _) hj
   have hc:b≤n:=min_le_right _ _
   rw[←sum_Ico_consecutive _ hb hc]
   apply Nat.add_le_add
   · calc
      _≤ ∑_∈Ico j b,w:=sum_le_sum fun _ hy=>h _ (mem_Ico.mp hy).1
      _=w*(b-j):=by rw[sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
      _≤_:=Nat.mul_le_mul_left w (by unfold b;omega)
   · by_cases ht:j+r≤n
     · simp[b,min_eq_left ht]
     simp[b,min_eq_right (le_of_not_ge ht)]
 · rw[Ico_eq_empty_of_le (by omega:n≤j),sum_empty]
   exact Nat.zero_le _
theorem kcd(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega
theorem kfN(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<aPM):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((kcd a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=kgH (r:=a.dj) (a.least q x) (Nat.succ_le_succ (kcd a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))
end
section
variable{a:Page}{q:baG}{i j k u v:ℕ}
def line(a:Page)(q:baG)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y
theorem ked(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di)),a.line q x≤a.row i 0 w:=by
 let n:=min a.di (a.stop-i)
 have hn: #(Ico i (min a.stop (i+a.di)))=n:=by rw[Nat.card_Ico];unfold n;omega
 by_cases h₀:n=0
 · rw[card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
 apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
 rw[Finset.sum_mul]
 calc
  _≤ ∑_∈Ico i (min a.stop (i+a.di)),a.row i 0 w:=by
   apply sum_le_sum
   intro x hx
   have hh:=kfN h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]
theorem kfO(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=ked h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)
def dQz(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v
theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.dQz i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((kfO hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega
theorem dQz.append(h:a.dQz i j u)(h':a.dQz j k v):a.dQz i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)
theorem d06.dLS(h:a.d06 i j v):a.dQz i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr
end
section
variable{a:Page}{q:baG}{i j k u v I₀:ℕ}
theorem dQz.aEm(h:a.dQz 0 a.stop v)(hv:v<aPM)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,kgy q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.kfd q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have aKV (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.gaW q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact kd8 (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold gaW at aKV
 choose! b hb hc using aKV
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))
open baw.avW.Mixed baw.avW ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:baG) (τ c I₀ fee:ℕ):Prop where
 dQ2:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<7*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 agt:0<c
 af6:τ*a.c≤a.τ*c
 cost:bb9*a.M+5000*bb9*q.b≤fee*100000000000000
def dRe(a:Page)(q:baG)(τ t c I₀ v:ℕ):=
 1024^2*(t*dQW q I₀+τ*a.cut*dQO q 0 0+c*dRd q)+6*τ*bb9*v
theorem dQz.dHd(ok:a.dQz 0 a.stop v)(hv:v<aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h):
  ∃b,dQH q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.aEm hv fit.dQ2 fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.dQY,
  fit.steps,fit.agt,fit.af6,fit.cost,hc,?_⟩
 have hh:dQ9 q τ (2*h) c a.cut bb9 I₀ a.length b≤a.dRe q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
end
end ahk.Geo.ahm.kUp.Page
end
end
section
open ahk.Geo.ahm.ahl (aaE dQV dQM)
namespace ahk.Geo.ahm.kUp.Uniform
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark baw.avW baw.avW.Mixed
structure dQH(q:baG) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<7*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+5000*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*principal S q.dQS q.dQT J (q.A-1) (q.B-1) h
variable{a:Page}{q:baG}{h J S τ c fee I₀ v:ℕ}
theorem dQZ(ok:a.dQz 0 a.stop v)(hv:v<Page.aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ c c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.principal S q.dQS q.dQT J (q.A-1) (q.B-1) h):
  ∃b,dQH q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.aEm hv fit.dQ2 fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.dQY,
  fit.steps,fit.agt,fit.af6,fit.cost,hc,?_⟩
 have hh:dQ9 q τ c c a.cut bb9 I₀ a.length b≤a.dRe q τ c c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
section
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
structure a9d where
 p:Page
 x:cfs
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 dRc:ℕ
 V:ℕ
namespace a9d
def aSZ(r:a9d)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def ak5(r:a9d)(a b:ℕ):baG:=⟨7,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47207+h-2*m
def dQP(r:a9d)(h:ℕ):=3*(h-r.save)
def full(r:a9d):=baq (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:a9d):=r.dRc*r.A*r.p.B
def aEZ(r:a9d)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*aaL r.x r.J r.A r.p.B h -
  36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*bb9*r.V)
def dcu(r:a9d):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<bb9∧r.A+r.ah*(r.p.W+r.p.W/2)≤bb9 ∧
 (r.p.D<7*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47207+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 bb9*r.p.M+5000*bb9*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5588∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178276+r.p.W ∧
 r.V<Page.aPM∧0<r.aEZ (max r.lo 1097:ℕ)∧0<r.aEZ r.p.top∧1097<r.p.top
instance (r:a9d):Decidable r.dcu:=by unfold dcu;infer_instance
structure aEg(r:a9d):Prop where
 atj:r.x.dQJ
 dLS:r.p.dQz 0 r.p.stop r.V
 aaE:ahl.aaE r.p.D r.p.W r.A r.p.B 7 r.al r.p.lo r.p.stop=r.F
 tails:dQV r.p.D r.p.W=r.dRc
 ready:r.dcu
variable{r:a9d}{a b h m:ℕ}
theorem interpolate(r:a9d)(l t h:ℤ):
  (t-l)*r.aEZ h=(t-h)*r.aEZ l+(h-l)*r.aEZ t:=by
 unfold aEZ aaL cfs.dQK
 ring
theorem dQ7(ok:r.aEg)(low:r.lo≤h)(cut:1097≤h)(high:h≤r.p.top):0<r.aEZ h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo 1097:ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo 1097:ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo 1097:ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo 1097:ℕ):ℤ))*r.aEZ h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem dQX(ok:r.aEg)(ha:r.al≤a)(hb:r.p.lo≤b):
  dQW (r.ak5 a b) (r.aSZ b)≤r.F:=by
 rw[←ok.aaE,aaE,dQM]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold dQW
 apply sum_le_sum
 intro i _
 simp only[dQO,ak5,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem aen(ok:r.aEg)(a b:ℕ):
  dRd (r.ak5 a b)=r.tail:=by
 rw[tail,←ok.tails,dQV,dQM]
 simp only[dRd,limit,baG.depth,baG.agE,ak5,dQO,mul_zero,Nat.sub_zero,sum_mul]
end a9d
end
end ahk.Geo.ahm.kUp.Uniform
namespace ahk.Geo.ahm.kUp.Uniform.a9d
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
variable{r:a9d}{a b h m:ℕ}
section
structure aj0(r:a9d) (a b h m:ℕ):Prop where
 low:r.lo≤h
 ahw:1097≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.aEg)(w:r.aj0 a b h m):Mixed.ajh r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.aEg)(w:r.aj0 a b h m):
  2*h≤r.dQP h∧tangent h m≤r.p.τ+(h-r.lo)∧r.dQP h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.dQP h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.dQP h=r.p.c+3*(h-r.lo):=by unfold dQP;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem adG(ok:r.aEg)(w:r.aj0 a b h m):
  r.p.Within (r.ak5 a b) (tangent h m) (r.dQP h) (r.aSZ b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold aSZ at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[ak5]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold aSZ
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*bb9) hb') (bb9*r.p.M)) hfee
end
section
theorem a4T(ok:r.aEg)(w:r.aj0 a b h m):
  36*(r.p.dRe (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) (r.aSZ b) r.V:ℤ) <
   6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=dQ7 ok w.low w.ahw w.high
 have hs:=dQ0 ok.atj r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.dRe (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) (r.aSZ b) r.V:ℤ) ≤
   1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*bb9*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.dQP h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=dQX ok w.tags.1 w.tags.2.2.1
  have h₄:dQO (r.ak5 a b) 0 0=r.full:=by simp[ak5,dQO,full]
  rw[Page.dRe,h₄,aen ok]
  push_cast
  have h₅:0≤(r.p.c:ℤ)+3*((h:ℤ)-r.lo):=by omega
  rw[h₂]
  gcongr
 unfold aEZ at hx
 dsimp only at hx
 linarith only[hh,hx,hs]
theorem dQ6(ok:r.aEg)(w:r.aj0 a b h m):
  ∃f,dQH (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) r.x.S r.J h r.p.cut (r.aSZ b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact dQZ ok.dLS hv (adG ok w) (a4T ok w)
end
end ahk.Geo.ahm.kUp.Uniform.a9d
namespace ahk.Geo.ahm.kUp.Uniform.dQA
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:a9d}(ok:r.aEg):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
end ahk.Geo.ahm.kUp.Uniform.dQA
noncomputable section
namespace ahk.Geo.ahm.kUp.Uniform
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
section
/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem dQU(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=7)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*51≤1/100)
  (hs:Γ⊆U₀)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<7*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ c c cut bb9 M R₀ μ (b i))
  (hsurplus:36*aav (dRf F A B d₀ w₀) τ c c cut I₀ R₀ b <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=dZQ (A-1) (B-1) agree hlift fit ht
 have hh:=fit.low
 refine bound l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
  (aLv g s U₀ A B d₀ w₀ τ c c) (fun _=>kUq F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem dRa(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=7)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*51≤1/100)
  (hs:Γ⊆U₀)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:dQH (dRf F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.agt
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine dQU l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs agree hlift fit ht
  rc.tag rc.span rc.dQY (fun i j m=>dQ8 bb9 (b i j m)) ?_ (bhu rc.bhu)
 intro i hi'
 exact(dQ4 rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.agt rc.af6
  hμ hprice' (b i) (rc.cover i hi')).dQ5 hc hτ rc.char c
end
section
variable{dQN:a9d}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem a9d.dQ1(ok:dQN.aEg)(win:dQN.aj0 (bbf F) (bbg F) h m)
  (hx:bbh F=7)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*51≤1/100)
  (hs:Γ⊆U₀)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hlift:dQC g s U₀ h (a9d.tangent h m) (dQN.dQP h))
  (l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hprice':μ≤rate bb9 dQN.p.top):
  Γ.card<dQN.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=a9d.dQ6 ok win
 have hf:dRf F dQN.A dQN.p.B dQN.p.D dQN.p.W=dQN.ak5 (bbf F) (bbg F):=by
  simp only[dRf,hx,hy,a9d.ak5]
 rw[←hf] at hb'
 exact dRa l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs agree hlift
  (a9d.fits ok win) (a9d.height ok win).1 b hprice' hb'
end
end ahk.Geo.ahm.kUp.Uniform
end
noncomputable section
namespace ahk.Geo.ahm.kUp.Uniform.dQA
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem Row.agx{fee gw6:ℕ}(u:Row 1097 1144 0 0 fee 1 80 1 gw6)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hl:a+1097≤B₀.natDegree)(hu:B₀.natDegree+a≤1144)
  (hx:bbh F=7)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤80)(hb:0<bbg F)(hb':bbg F≤gw6)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hw:μ≤rate bb9 1144)
  (hs:Γ⊆U₀)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P):
  Γ.card<fee*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u _ _ ha ha' hb hb'
 let h:=B₀.natDegree+a
 have hmin:1097≤h:=by unfold h;omega
 have hmax:h≤1144:=hu
 have win:b.aj0 (bbf F) (bbg F) h 0:=
  ⟨by omega,hmin,by omega,by omega,by omega,ht⟩
 have hh:dQC g s U₀ h (a9d.tangent h 0) (b.dQP h):=by
  obtain⟨hv,doLift⟩:=baw.Lift.d3g.d3j ch hl hu
  change _≤h at hv
  unfold a9d.tangent a9d.dQP
  apply doLift<;>unfold h at *<;>omega
 have hr:μ*51≤1/100:=by
  refine le_trans (mul_le_mul_of_nonneg_right hw (by norm_num)) ?_
  norm_num[rate,bee,bb9]
 rw[←h₄]
 exact a9d.dQ1 hc win hx hy ha (by omega) hb on₀ hp hμ hr hs agree hh law graph asH (h₁.symm ▸ hw)
end ahk.Geo.ahm.kUp.Uniform.dQA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Geo.f2k
open scoped Classical
def pvl:ℕ:=92151602049024*4000000*343392
structure prb where
 u:ℕ
 v:ℕ
 a:ℕ
 b:ℕ
def prb.fits(p:prb)(n:ℕ):Bool:=
 decide (n*p.u≤88021∧n*p.v≤28892∧n*p.a≤3999999∧n*p.b≤343391)
def prb.agE(p:prb)(n:ℕ):ℕ:=
 boxes (88021-n*p.u) (28892-n*p.v)*((3999999-n*p.a+1)*(343391-n*p.b+1))
def prb.cell(p:prb)(i:ℕ):=6144*p.agE (i+1)
def prb.sound(p:prb)(t:List Block):Bool:=
 (!p.fits (length t+1)) && covered p.cell 0 t
def pvj(t:List Block)(w:ℕ)(ajC:List (ℕ×ℕ)):Bool:=
 ajC.all fun q=>decide (100000000*w*lKq (q.1*pvl) t <
  1024*q.2*1000*88024*pvl)
def pvh(p:prb)(w:ℕ)(ajC:List (ℕ×ℕ)):Prop:=
 ∃n,p.fits (n+1)=false∧ ∀k f,(k,f)∈ajC →
  100000000*w*bbK n (fun i=>min (k*pvl) (6144*p.agE (i+1))) <
   1024*f*1000*88024*pvl
theorem pvq{p:prb}{t:List Block}{w:ℕ}{ajC:List (ℕ×ℕ)}
  (hs:p.sound t=true)(h:pvj t w ajC=true):pvh p w ajC:=by
 simp only[prb.sound,Bool.and_eq_true,Bool.not_eq_true'] at hs
 refine⟨length t,hs.1, ?_⟩
 intro k f hk
 have h₀:=of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
 have hv:=pvk (k*pvl) hs.2
 simp only[Nat.zero_add,prb.cell] at hv
 rw[bbL]
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀
/-- The extra degrees removed by the strengthened forced-factor argument. -/
def prb.j95(d n:ℕ):ℕ:=if d+1≤n then n-2 else 0
def prb.pvn(p:prb)(d:ℕ)(n:ℕ):Bool:=
 decide (n*p.u+prb.j95 d n≤88021∧n*p.v+prb.j95 d n≤28892 ∧
  n*p.a≤3999999∧n*p.b≤343391)
def prb.pvo(p:prb)(d:ℕ)(n:ℕ):ℕ:=
 boxes (88021-n*p.u-prb.j95 d n) (28892-n*p.v-prb.j95 d n) *
  ((3999999-n*p.a+1)*(343391-n*p.b+1))
def prb.pvm(p:prb)(d:ℕ)(i:ℕ):=6144*p.pvo d (i+1)
def prb.ouY(p:prb)(d:ℕ)(t:List Block):Bool:=
 (!p.pvn d (length t+1)) && covered (p.pvm d) 0 t
def psl(d:ℕ)(p:prb)(w:ℕ)(ajC:List (ℕ×ℕ)):Prop:=
 ∃n,p.pvn d (n+1)=false∧ ∀k f,(k,f)∈ajC →
  100000000*w*bbK n (fun i=>min (k*pvl) (6144*p.pvo d (i+1))) <
   1024*f*1000*88024*pvl
theorem puS{d:ℕ}{p:prb}{t:List Block}{w:ℕ}{ajC:List (ℕ×ℕ)}
  (hs:p.ouY d t=true)(h:pvj t w ajC=true):psl d p w ajC:=by
 simp only[prb.ouY,Bool.and_eq_true,Bool.not_eq_true'] at hs
 refine⟨length t,hs.1, ?_⟩
 intro k f hk
 have h₀:=of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
 have hv:=pvk (k*pvl) hs.2
 simp only[Nat.zero_add,prb.pvm] at hv
 rw[bbL]
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀
def dLU(a x:ℕ):=min (a*pvl) (6144*x)
def pvi(x:ℕ):ℚ:=6*(x:ℚ)/pvl
variable{M s w h W:ℕ}{rows:aeP (value M)}{p:prb}{ajC:List (ℕ×ℕ)}
def pvg(rows:aeP (value M))(s W:ℕ)(p:prb):=
 ∀i<rows.n,0<rows.R i→ ∀j:ℕ,
  value (s+215100)*rows.scale+(j:ℚ)*(W:ℕ)<(i:ℚ)+1 →
  p.fits (j+1)=true∧rows.R i≤pvi (p.agE (j+1))
theorem pvh.nl8(ht:pvh p w ajC)(hh:0<h)
  (hs:rows.scale=(h*88024:ℕ))(hm:j3L rows (aNJ ajC) s)
  (hW:1000*W≤w*h)(hb:pvg rows s W p):False:=by
 let z:=value (s+215100)
 have hz:0≤z:=hG6 _ _
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*W≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(W:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(pvl:ℚ):=by exact_mod_cast (show 0<pvl by decide)
 obtain⟨a,b,hab,ht⟩:=hm
 change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale≤_ at ht
 let cost:=fun j=>dLU a (p.agE (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/pvl:=by positivity
 have bound:=pvp rows a m L₀ W _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold pvi at h
  apply(le_div_iff₀ hd).mpr
  unfold cost dLU
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=bbK m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[bbL,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*1000*88024*pvl:=by
  exact_mod_cast (show 100000000*w*S<1024*b*1000*88024*pvl from hc a b hab)
 push_cast at hh₁
 have hW':1000*(W:ℚ)≤(w:ℚ)*h:=by exact_mod_cast hW
 linarith only[hh₁,mul_le_mul_of_nonneg_right hW' (Nat.cast_nonneg S),mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
def pvf(d:ℕ)(rows:aeP (value M))(s W:ℕ)(p:prb):=
 ∀i<rows.n,0<rows.R i→ ∀j:ℕ,
  value (s+215100)*rows.scale+(j:ℚ)*(W:ℕ)<(i:ℚ)+1 →
  p.pvn d (j+1)=true∧rows.R i≤pvi (p.pvo d (j+1))
theorem psl.nl8{d:ℕ}(ht:psl d p w ajC)(hh:0<h)
  (hs:rows.scale=(h*88024:ℕ))(hm:j3L rows (aNJ ajC) s)
  (hW:1000*W≤w*h)(hb:pvf d rows s W p):False:=by
 let z:=value (s+215100)
 have hz:0≤z:=hG6 _ _
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*W≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(W:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(pvl:ℚ):=by exact_mod_cast (show 0<pvl by decide)
 obtain⟨a,b,hab,ht⟩:=hm
 change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale≤_ at ht
 let cost:=fun j=>dLU a (p.pvo d (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/pvl:=by positivity
 have bound:=pvp rows a m L₀ W _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold pvi at h
  apply(le_div_iff₀ hd).mpr
  unfold cost dLU
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=bbK m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[bbL,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*1000*88024*pvl:=by
  exact_mod_cast (show 100000000*w*S<1024*b*1000*88024*pvl from hc a b hab)
 push_cast at hh₁
 have hW':1000*(W:ℚ)≤(w:ℚ)*h:=by exact_mod_cast hW
 linarith only[hh₁,mul_le_mul_of_nonneg_right hW' (Nat.cast_nonneg S),mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
def prO:prb:=⟨154,0,0,0⟩
def prP:prb:=⟨122,12,0,0⟩
def pr0:prb:=⟨108,19,0,0⟩
def psc:prb:=⟨99,22,0,0⟩
def psd:prb:=⟨94,24,0,0⟩
def pse:prb:=⟨90,25,0,0⟩
def psf:prb:=⟨85,26,0,0⟩
def psg:prb:=⟨82,27,0,0⟩
def psh:prb:=⟨76,28,0,0⟩
def psj:prb:=⟨71,29,0,0⟩
def prQ:prb:=⟨62,30,0,0⟩
def prR:prb:=⟨53,32,0,0⟩
def prS:prb:=⟨35,34,0,0⟩
def prT:prb:=⟨0,38,0,0⟩
def prU:prb:=⟨6,1,0,0⟩
def prV:prb:=⟨4,1,0,6⟩
def prW:prb:=⟨2,2,0,0⟩
def prX:prb:=⟨9,0,0,0⟩
def prY:prb:=⟨0,0,0,38⟩
def prZ:prb:=⟨0,0,35001,0⟩
def pr1:prb:=⟨5,1,0,1⟩
def pr2:prb:=⟨4,1,326,0⟩
def pr3:prb:=⟨1,2,59,0⟩
def pr4:prb:=⟨1,2,48,1⟩
def pr5:prb:=⟨1,2,37,2⟩
def pr7:prb:=⟨1,2,26,3⟩
def pr8:prb:=⟨1,2,15,4⟩
def pr9:prb:=⟨1,2,4,5⟩
def psa:prb:=⟨1,2,0,6⟩
def psb:prb:=⟨1,1,0,31⟩
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
def pvB:List Block:=[⟨15,0x18200d10288245f2f928000000⟩,⟨24,0x24ff7e32d19d59776378000000⟩,⟨41,0x3aa4919de5ed2005e450000000⟩,⟨30,0x27435d400a53f2111da6000000⟩,⟨13,0x100e9e0ccb4f1c32a1fe000000⟩,⟨7,0x8680e6d15bb065ae7be000000⟩,⟨5,0x5e6e39308dcce1e512e000000⟩,⟨7,0x81e6ec83648d46061f6000000⟩,⟨6,0x6d354d5eb5bb11e4cb6000000⟩,⟨3,0x35dd55508a01086e324000000⟩,⟨3,0x355f1f115418b2c0baa000000⟩,⟨4,0x46652a5f719b13ba3ec000000⟩,⟨3,0x3438a07dd64fead6a38000000⟩,⟨3,0x33ba6a3ea06795292be000000⟩,⟨3,0x333c33ff6a7f3f7bb44000000⟩,⟨5,0x544bde1d39b35613cd4000000⟩,⟨3,0x31eba356dabe5b02754000000⟩,⟨4,0x41cb30117a77f411e24000000⟩,⟨6,0x610c13478402d08344a000000⟩,⟨6,0x5f133a4aac6179cd662000000⟩,⟨7,0x6c6db1c23894079f1a6000000⟩,⟨8,0x78a1aaa646fdcd86b78000000⟩,⟨6,0x582c42d5b9acca50db6000000⟩,⟨3,0x2b58d00c0bf9e4a43a4000000⟩,⟨4,0x39076badbc1cab943e4000000⟩,⟨6,0x53e66cb1e679e3c6cea000000⟩,⟨5,0x44690a2870ade2b0140000000⟩,⟨3,0x28638a90c887e2936c8000000⟩,⟨4,0x3515b9b40cd9fe28814000000⟩,⟨11,0x8d76cd6bb530698e9ae000000⟩,⟨16,0xc1eefd9856db7a00930000000⟩,⟨22,0xf3c2c539afb8e72bc0e000000⟩,⟨30,0x121ac52740cb9511cfbe000000⟩,⟨38,0x12824ebed911ef4d8d4e000000⟩,⟨65,0x1c38287d8b74c7f4536e000000⟩,⟨15,0x46bd4aa961153c75256000000⟩,⟨8,0x1d5eadbf2c555c9db90000000⟩,⟨10,0x1dc7209c65d93d40f1a000000⟩,⟨22,0x2bac8360a345b3628a6000000⟩,⟨72,0x2267a8ed1ebcc9385d0000000⟩,⟨25,0x27665cf032430d02a000000⟩]
theorem pvC:prO.sound pvB=true :=Kq
theorem prg:pvh prO 15046 ouZ:=pvq pvC Kq
def pvD:List Block:=[⟨13,0x14e8820c635fb971b24c000000⟩,⟨21,0x20659f0d36183c0ff2c8000000⟩,⟨39,0x37c926eb9d737dfa4f50000000⟩,⟨29,0x25ed8ec24900af2df048000000⟩,⟨13,0x100d68601385896239d4000000⟩,⟨7,0x867bfdb4571326da364000000⟩,⟨5,0x5e71b90a81ab3662574000000⟩,⟨8,0x9455b0022e76bf22cd0000000⟩,⟨5,0x5afcfa959f39c7abf80000000⟩,⟨4,0x47d83ea5cba50db32b8000000⟩,⟨3,0x3555b47e81a353e5b60000000⟩,⟨4,0x466292ac793af0ef308000000⟩,⟨3,0x343ecacffa0dcf854dc000000⟩,⟨4,0x44f07928478e7f76198000000⟩,⟨3,0x332a8d88b0acc5072d8000000⟩,⟨5,0x5441e3cf2197fdd6218000000⟩,⟨3,0x31f21c234cbf59bf6f8000000⟩,⟨5,0x523c09d94c0f0927af8000000⟩,⟨6,0x6107465f3f4e7b424fc000000⟩,⟨7,0x6ef094bb551b759fb38000000⟩,⟨7,0x6c8754eb2153e666d84000000⟩,⟨9,0x8808413587e8393e41c000000⟩,⟨7,0x671b52cea3e0dc27fc4000000⟩,⟨5,0x4837bee8dd47c071b94000000⟩,⟨4,0x38ec3f0d66297c8aa48000000⟩,⟨7,0x61ced9166ece9165204000000⟩,⟨6,0x520520c8c1a24bff6dc000000⟩,⟨3,0x2862f123172abf8f0c0000000⟩,⟨6,0x4f88f9b20f968d9f684000000⟩,⟨13,0xa6b97bc751779bec6c8000000⟩,⟨20,0xf1d194811ea6dfcdab8000000⟩,⟨28,0x1358df4b0f8f8054fde8000000⟩,⟨41,0x18afafce51032c1b5b2c000000⟩,⟨56,0x1b2bc2eb59832cdc83b0000000⟩,⟨35,0xd69e6250856d05dd5fc000000⟩,⟨114,0x1c4803a314e72a7cfeda000000⟩,⟨10,0x24b8fbbb33a7e959656000000⟩,⟨13,0x269fcdfb56d6927414a000000⟩,⟨27,0x35a81047c3c0ef7ec26000000⟩,⟨91,0x2c1422f64019aafeee0000000⟩,⟨32,0x33f2d939620935bc0000000⟩]
theorem pvN:prP.sound pvD=true :=Kq
theorem prh:pvh prP 15046 ouZ:=pvq pvN Kq
def pvO:List Block:=[⟨12,0x134b0cb39a919dd475fa000000⟩,⟨19,0x1d4cd9c3085a4d53aece000000⟩,⟨36,0x337a6037a92dcec3ff9c000000⟩,⟨27,0x234ca72ea745f414fe7a000000⟩,⟨12,0xed15513c36558aa9406000000⟩,⟨6,0x73696b5541ad5c11aec000000⟩,⟨6,0x715affda119487803c6000000⟩,⟨7,0x81ae0362834abff06f4000000⟩,⟨5,0x5af3c3ad12864b01e7a000000⟩,⟨3,0x35e88fb531010690b6e000000⟩,⟨4,0x471bbe4ec026ba86ed2000000⟩,⟨3,0x34c1f9c9106abc8e6b6000000⟩,⟨3,0x344556da292e9a198f6000000⟩,⟨4,0x44f0729585b976e8bdc000000⟩,⟨3,0x33243ef5ec55458ad0a000000⟩,⟨4,0x4371ef9845d2321a9be000000⟩,⟨4,0x4299a1fef7e398da84a000000⟩,⟨4,0x41c2fa3601d4d3456c6000000⟩,⟨6,0x611593af26990a13b7c000000⟩,⟨7,0x6eed9390aefb32d7ac0000000⟩,⟨7,0x6c7127c221305188436000000⟩,⟨9,0x87d466d1795ad8c0ce2000000⟩,⟨7,0x66e3841c36a4ea84ade000000⟩,⟨4,0x39b9bc9a07f339c0b2e000000⟩,⟨4,0x38f4d01cdf64711697a000000⟩,⟨7,0x61d7701cf94aeb04a74000000⟩,⟨6,0x5207551071bc2a34726000000⟩,⟨3,0x2862adc3467f0f239c6000000⟩,⟨6,0x4f8725be8235bbe6054000000⟩,⟨13,0xa6b4c4223d1e3245072000000⟩,⟨20,0xf1e4aa6e79536798bce000000⟩,⟨29,0x140b4628452802ab95b2000000⟩,⟨43,0x19e4ff1c79156b5fbe46000000⟩,⟨62,0x1e11e0094b98b63161e6000000⟩,⟨41,0xfb2290a1fb1230d2422000000⟩,⟨58,0x11402278b7f90218d98c000000⟩,⟨29,0x6b1871eccb6d67b5892000000⟩,⟨36,0x6b97106b7d1510c2490000000⟩,⟨69,0x8a2bddd9bf16d616cd2000000⟩,⟨150,0x6ea80d70cdb1c24bfce000000⟩,⟨37,0x3d3179f99c99f08d0000000⟩]
theorem pvP:pr0.sound pvO=true :=Kq
theorem prt:pvh pr0 15046 ouZ:=pvq pvP Kq
def pvQ:List Block:=[⟨11,0x11b39960d7f0b7e42778000000⟩,⟨19,0x1d56e40456f7a161cbe0000000⟩,⟨35,0x321ae3b142d4a9cb43a8000000⟩,⟨27,0x2354da4eabb515e07c40000000⟩,⟨12,0xed11f072c90a0296400000000⟩,⟨6,0x735b75f1e150c1c2a18000000⟩,⟨5,0x5e896cf4c2d7c455f20000000⟩,⟨7,0x81f1fd782f5c4c1cb80000000⟩,⟨6,0x6d2c73931dbd4537008000000⟩,⟨3,0x35d4a0a0bc9b3571178000000⟩,⟨3,0x3554972bb6289bf7e60000000⟩,⟨3,0x34d5527a5e722aef368000000⟩,⟨4,0x45ad1d3b116c1ab1980000000⟩,⟨3,0x33af56cf457430d30c0000000⟩,⟨3,0x33329dd2e2488dec4f8000000⟩,⟨5,0x5441426da7b0faf5b48000000⟩,⟨3,0x31e9ba0179461aa50b8000000⟩,⟨4,0x41cf6586d58a016abe0000000⟩,⟨7,0x71269b7d675ba4c7980000000⟩,⟨6,0x5ef794e5cff3107c5e8000000⟩,⟨7,0x6c78be29a8f8b4006b8000000⟩,⟨9,0x87d7e20d3d87a36b5c8000000⟩,⟨7,0x66e2afcd8585c376738000000⟩,⟨4,0x39b7fe81d5519a48660000000⟩,⟨4,0x38f25bf5f0e87e1e3a0000000⟩,⟨7,0x61d1ad8966281a5df80000000⟩,⟨6,0x5201912da81c063fcc8000000⟩,⟨3,0x285fbaafcb207dddeb8000000⟩,⟨5,0x425e0d89656af5d9a88000000⟩,⟨14,0xb3caf01025df5ba1858000000⟩,⟨20,0xf1dbd559462e45576a0000000⟩,⟨29,0x140d70a5f6988495be60000000⟩,⟨44,0x1a80d6f48c167503e520000000⟩,⟨64,0x1f028df807f9d45e2400000000⟩,⟨43,0x10705f0aa63e84134860000000⟩,⟨61,0x1226bdf43d2337f460a0000000⟩,⟨32,0x769bc73addfefcb8e00000000⟩,⟨41,0x7ab757ebf51f51727c8000000⟩,⟨82,0xa397af2b94e87d71b18000000⟩,⟨195,0x765715981a4b84d2f40000000⟩,⟨40,0x413d5c2de003695b4000000⟩]
theorem pvR:psc.sound pvQ=true :=Kq
theorem prE:pvh psc 15046 ouZ:=pvq pvR Kq
def pvS:List Block:=[⟨11,0x11b20e74b2b23eebd194000000⟩,⟨19,0x1d4de79ddf40f1ee032a000000⟩,⟨34,0x309c12999324e90cd702000000⟩,⟨27,0x2346a32ff4498b16c6a4000000⟩,⟨11,0xd9109da1d1df0a35a72000000⟩,⟨6,0x7358c9d2d395e7ec96e000000⟩,⟨5,0x5e8037e5a4f60245a62000000⟩,⟨7,0x81dad780c071d5a5322000000⟩,⟨5,0x5b06bae7609ac0ce76a000000⟩,⟨3,0x35ee97a0162f4000c4e000000⟩,⟨4,0x471e41dddc79ac4d6ac000000⟩,⟨3,0x34bfd828943104abaf4000000⟩,⟨3,0x343f7173afc966cdd92000000⟩,⟨3,0x33bfd8dbbf1c571f8d0000000⟩,⟨4,0x443ab34415e0675dac4000000⟩,⟨4,0x435b2f5c237152446a4000000⟩,⟨3,0x31f2d7bc6244fc31ebe000000⟩,⟨4,0x41d8921e4093daf99ec000000⟩,⟨7,0x712ebbbdae3d2cba398000000⟩,⟨6,0x5ef6d7590ea12a95712000000⟩,⟨7,0x6c6f54da53d2ee6c712000000⟩,⟨9,0x87bf03e15422d6937be000000⟩,⟨6,0x583d84377c9c522dc0a000000⟩,⟨4,0x39d672315ab2aeabb34000000⟩,⟨5,0x473254c644b0da9c02c000000⟩,⟨7,0x61a539ef21ca85008b0000000⟩,⟨5,0x4450b59b5c8b4796234000000⟩,⟨3,0x286c4ce609140e3d714000000⟩,⟨6,0x4f95f9b029bd9b5faa2000000⟩,⟨13,0xa6c48e42b0953e885c0000000⟩,⟨20,0xf1deee0eeea9cbde88c000000⟩,⟨29,0x1409629b91f93995ffc6000000⟩,⟨44,0x1a747c76ed6b58ac54bc000000⟩,⟨63,0x1e81bfd06c314867fe56000000⟩,⟨44,0x10d26056f67aaed85374000000⟩,⟨62,0x12680bff5686f5120266000000⟩,⟨33,0x79ed189fba215085fb6000000⟩,⟨41,0x7ab66b5dd8d4b4b0d7c000000⟩,⟨88,0xafa414d83bf02af7e08000000⟩,⟨236,0x810f58f242a2774abcc000000⟩,⟨42,0x45f531c2a2cbc6776000000⟩]
theorem pvT:psd.sound pvS=true :=Kq
theorem prF:pvh psd 15046 ouZ:=pvq pvT Kq
def pvU:List Block:=[⟨11,0x11b1fec0abaf9ff4c77a000000⟩,⟨19,0x1d4ce51e4a73c08367ce000000⟩,⟨34,0x3097ffdf81e3aff673d8000000⟩,⟨26,0x22007637417ad8c90e1e000000⟩,⟨11,0xd996cb4b014723d8c82000000⟩,⟨7,0x86af4cc6f6897f886a0000000⟩,⟨5,0x5e6ebdac18253102c6a000000⟩,⟨7,0x81c167a8f95dade161a000000⟩,⟨5,0x5af47c3c1ae4e87e7e4000000⟩,⟨3,0x35e3437e028c1ff3b78000000⟩,⟨3,0x35613633b93c096d02a000000⟩,⟨4,0x4662aeba46025380f86000000⟩,⟨3,0x3433df9bf30d010427e000000⟩,⟨3,0x33b488e38343184db1a000000⟩,⟨3,0x333561c0420d00dbc20000000⟩,⟨5,0x5441b476dd6533ab6f8000000⟩,⟨3,0x31e71551272697cd514000000⟩,⟨4,0x41c910d6960ed2245f4000000⟩,⟨6,0x6114c301e927ebfad66000000⟩,⟨7,0x6ede8a2955fdb96a5dc000000⟩,⟨7,0x6c542c0dbd095cb984e000000⟩,⟨8,0x78becfae61e37c1e04c000000⟩,⟨7,0x6704cd9dd54959be754000000⟩,⟨4,0x39c78185701c36797d2000000⟩,⟨4,0x38ff2a44308dedb4d46000000⟩,⟨7,0x61e1c21ea279687dd18000000⟩,⟨6,0x52098c1142c8ffbdc8c000000⟩,⟨3,0x2861ea739a5460bf57c000000⟩,⟨5,0x425ea1502a8e8073c78000000⟩,⟨13,0xa7312543b3f35a9fa22000000⟩,⟨21,0xfe2e87d0be8cfaffade000000⟩,⟨28,0x135d64cb3feb17e3e7f6000000⟩,⟨45,0x1b1858f43ee2c220db72000000⟩,⟨63,0x1e83e6f9b9aaf100edc0000000⟩,⟨44,0x10da07f85b8e652ef20e000000⟩,⟨63,0x12bd22da6f0ccee08a8c000000⟩,⟨33,0x7a3afe7249c413a8754000000⟩,⟨43,0x80c57abc408c3ec48aa000000⟩,⟨90,0xb329d50ecff9b9e3fc8000000⟩,⟨271,0x8944c39e30b183869f8000000⟩,⟨44,0x4773594fb4fd35e10000000⟩]
theorem pvV:pse.sound pvU=true :=Kq
theorem prG:pvh pse 15046 ouZ:=pvq pvV Kq
def pvW:List Block:=[⟨11,0x11b1fe30ffe886659198000000⟩,⟨19,0x1d4d976de0d6f83382c0000000⟩,⟨34,0x309b501764de1801c7a8000000⟩,⟨27,0x2346546ff4eb0383ad18000000⟩,⟨11,0xd9117352f8f34d56a00000000⟩,⟨6,0x735a2ad72e841fdb208000000⟩,⟨5,0x5e81ece763b83227c60000000⟩,⟨7,0x81de2827a7cb8d05680000000⟩,⟨5,0x5b09cea4497b474ac20000000⟩,⟨3,0x35f0bd30a4056f853e0000000⟩,⟨4,0x47217c4f4a49a92dca0000000⟩,⟨3,0x34c28cb1bccb9c45678000000⟩,⟨3,0x3442665e875ff0c4280000000⟩,⟨3,0x33c30ffe78e4461be88000000⟩,⟨4,0x443f66eca404d199f60000000⟩,⟨4,0x43606038ac1c0ee3720000000⟩,⟨3,0x31f71111fe3eab5cf60000000⟩,⟨5,0x523436ede0171097e20000000⟩,⟨6,0x60e51e8b1038a91e438000000⟩,⟨6,0x5f02714bf9e5e0ecc28000000⟩,⟨7,0x6c7e879ca2196cbe280000000⟩,⟨9,0x87d54f58211f6c6d680000000⟩,⟨6,0x584e2cd21b64195b6d8000000⟩,⟨5,0x483bae41f70531fac48000000⟩,⟨4,0x38e8e51523fe62e1e60000000⟩,⟨7,0x61bd43d91b8fac381d8000000⟩,⟨5,0x446337c925f631a37c8000000⟩,⟨4,0x35dd5f7f62c84956160000000⟩,⟨5,0x42491d4ba801aa4a220000000⟩,⟨13,0xa6ffadb3516731de278000000⟩,⟨21,0xfdf3c626b4156180fc0000000⟩,⟨28,0x135aeb5b5fe5dddf78c0000000⟩,⟨45,0x1b19ed33cf8b29df3fe8000000⟩,⟨64,0x1efcf0ce1e7a6651d400000000⟩,⟨44,0x10d63cea0e5cd6e449a0000000⟩,⟨64,0x13050b7fbf77442b9800000000⟩,⟨33,0x7a248240cd712f80a00000000⟩,⟨44,0x83b28a380b8f31fe1e0000000⟩,⟨92,0xb6b697513956e894ba0000000⟩,⟨295,0x8fc5c4fe98b89366c80000000⟩,⟨71,0x99aaa0246cabe7948000000⟩]
theorem pvX:psf.sound pvW=true :=Kq
theorem prH:pvh psf 15046 ouZ:=pvq pvX Kq
def pvY:List Block:=[⟨11,0x11b18f0319bf61b7a46e000000⟩,⟨19,0x1d4a5b7a493d498cfeee000000⟩,⟨34,0x308e75e4c30d6c80e444000000⟩,⟨26,0x21f57f4af6e046426d60000000⟩,⟨11,0xd93f9c86af9f0ba2f6c000000⟩,⟨6,0x736ceae8c73264cb5c2000000⟩,⟨5,0x5e8e126e7d52e31e5ca000000⟩,⟨7,0x81eaa2a110a7c846010000000⟩,⟨5,0x5b0f008fcc03ff53e20000000⟩,⟨4,0x47d0fc3f7ea46227518000000⟩,⟨3,0x35443a4f9e3ad957ce6000000⟩,⟨3,0x34c1f79c17ebf5d0eca000000⟩,⟨3,0x34412d36eb6d687bb48000000⟩,⟨3,0x33c092ddd9aa3d08d88000000⟩,⟨4,0x443ad81236fa450db08000000⟩,⟨4,0x435a2fe935843f4b17c000000⟩,⟨3,0x31f187121cabc72bde4000000⟩,⟨4,0x41d5afbe63a7bfbfbc6000000⟩,⟨7,0x71271fbf9bf912aaafe000000⟩,⟨6,0x5eee2a14b5f4a080c60000000⟩,⟨7,0x6c62e6931a1864c1f7c000000⟩,⟨8,0x78cc1839bbf553c8c80000000⟩,⟨7,0x670d7eb700fa8462244000000⟩,⟨4,0x39cb94d1f4c5ab32fb0000000⟩,⟨4,0x39028198d8c000dfe14000000⟩,⟨7,0x61e62f77c3f6687a550000000⟩,⟨6,0x520b7b240577d7f1b66000000⟩,⟨3,0x28621562502fea9bc82000000⟩,⟨5,0x425edbddd1098f405e6000000⟩,⟨13,0xa72caebc6128f59fcfe000000⟩,⟨21,0xfe1d1f0f49e59347dbc000000⟩,⟨28,0x135aed50623b3edf0638000000⟩,⟨44,0x1a86009cbed65fcdd05c000000⟩,⟨64,0x1f0979f256e99778e760000000⟩,⟨44,0x10d6964a6801c92c5268000000⟩,⟨63,0x12bcf939c099b04a7434000000⟩,⟨34,0x7dc896a5930b8b088ac000000⟩,⟨43,0x8078709e44355869224000000⟩,⟨91,0xb52bda818f52880ce5c000000⟩,⟨301,0x913e0132cba3230fe98000000⟩,⟨105,0xab9991cb5c6ae26f8000000⟩]
theorem pvZ:psg.sound pvY=true :=Kq
theorem prI:pvh psg 15046 ouZ:=pvq pvZ Kq
def pv0:List Block:=[⟨11,0x11b1ec6abd36dad9e32c000000⟩,⟨19,0x1d4d2ce3d520dbb1ac46000000⟩,⟨34,0x3099a7df3d852d06e9ce000000⟩,⟨26,0x2202c159b73ffd2e8ffe000000⟩,⟨11,0xd9aa73ed425e2a572c8000000⟩,⟨7,0x86bd6bed9b7d765b086000000⟩,⟨5,0x5e792d0049ba2d6db7e000000⟩,⟨7,0x81d14cc56b1b950070e000000⟩,⟨5,0x5b00319b79d3a8a4cd6000000⟩,⟨3,0x35eaccebcba4cce7692000000⟩,⟨4,0x47195eb5b6a17273d04000000⟩,⟨3,0x34bc50c84edf541c5ac000000⟩,⟨3,0x343c0a52604168f093e000000⟩,⟨3,0x33bc93fb58fc8d3d6f0000000⟩,⟨3,0x333ded1a5b05e424672000000⟩,⟨5,0x544ff461712c31e5786000000⟩,⟨3,0x31f021548d081d72e62000000⟩,⟨4,0x41d5380be0e067dd044000000⟩,⟨7,0x7129a52a3999858b4f8000000⟩,⟨6,0x5ef353b96dda6a4009e000000⟩,⟨7,0x6c6c4ccc942ad8790de000000⟩,⟨9,0x87bcf1afadda7156312000000⟩,⟨6,0x583d5c34f0e687b1d16000000⟩,⟨4,0x39d6eac86eec07effbc000000⟩,⟨5,0x47339816fe50c622e54000000⟩,⟨7,0x61a84e30084c1eabc20000000⟩,⟨5,0x4453e26201698b2f4cc000000⟩,⟨3,0x286e9becbad24bc6f8c000000⟩,⟨6,0x4f9b876d40469cf7f6e000000⟩,⟨13,0xa6d510d764e39634c40000000⟩,⟨20,0xf2052c99a66d4dfb684000000⟩,⟨29,0x140ec0fccccef2f7e18a000000⟩,⟨44,0x1a81732a9c0083491494000000⟩,⟨64,0x1f0bfceb45879f8918c0000000⟩,⟨45,0x1134ab57fd4bcf4468c4000000⟩,⟨63,0x12b03648b938d8427d70000000⟩,⟨33,0x7a1f226072e81576570000000⟩,⟨43,0x80ebb978b0c4984a144000000⟩,⟨92,0xb745dd71abee3c03e44000000⟩,⟨291,0x8e76f3fcd4ee51f7ab6000000⟩,⟨73,0x92d2885c20c01719e000000⟩]
theorem pv1:psh.sound pv0=true :=Kq
theorem prJ:pvh psh 15046 ouZ:=pvq pv1 Kq
def pv2:List Block:=[⟨11,0x11b23a0a1f111e1799e9000000⟩,⟨19,0x1d4e3d8b3e7f7c816e47000000⟩,⟨34,0x309d0d59fdc814dd32e0000000⟩,⟨27,0x2347e049d128b57642d5000000⟩,⟨11,0xd91ab371d55f12bf391000000⟩,⟨6,0x735effd725ffaffbe1d000000⟩,⟨5,0x5e85e92f7c712c73d68000000⟩,⟨7,0x81e2f43c0eccd360ee3000000⟩,⟨5,0x5b0d37b3f8487cc54ca000000⟩,⟨4,0x47d11a80fc0e8aaaedf000000⟩,⟨3,0x3545050de27cceda4a2000000⟩,⟨3,0x34c444b68a878b23915000000⟩,⟨3,0x3443acbd33a246b190b000000⟩,⟨3,0x33c4894e29fb6d4b38b000000⟩,⟨4,0x4440f331f61b86f2bbf000000⟩,⟨4,0x4361aea4383e4384fe7000000⟩,⟨3,0x31f7b947364775749ec000000⟩,⟨5,0x5235660a258cbd80d1a000000⟩,⟨6,0x60e5c7af8f7c861eefb000000⟩,⟨6,0x5f0271bdabf113d0e3a000000⟩,⟨7,0x6c7d802d9ca84597037000000⟩,⟨9,0x87d2d8ed40fecf97c95000000⟩,⟨6,0x584b74a4e056cd13067000000⟩,⟨5,0x4838a5348d21d9a50d1000000⟩,⟨4,0x38e628d65d3793eaa79000000⟩,⟨7,0x61b7af147eda53e0fc2000000⟩,⟨5,0x445e3da06bc802cc0a9000000⟩,⟨3,0x2874e128f4092b124dd000000⟩,⟨6,0x4fa766a7c2c88bd3eb6000000⟩,⟨13,0xa6ecb916a1eb5c526e1000000⟩,⟨20,0xf223f9bb08581f82587000000⟩,⟨29,0x1410a57ee926d005e4dd000000⟩,⟨44,0x1a81e54a2f5b742a6659000000⟩,⟨64,0x1f068f4b75d3bcd80030000000⟩,⟨44,0x10d3fcc0a68d94323c09000000⟩,⟨63,0x12b52073fcb9b3875ad0000000⟩,⟨33,0x79f8efc68f094f983f8000000⟩,⟨42,0x7dcccd3206bcaa53fa9000000⟩,⟨90,0xb3a565a9d79eb0a5052000000⟩,⟨274,0x89c6936d5796e44432b000000⟩,⟨59,0x7b4ec717b8722384c000000⟩]
theorem pv3:psj.sound pv2=true :=Kq
theorem prK:pvh psj 15046 ouZ:=pvq pv3 Kq
def pvE:List Block:=[⟨11,0x11b3b2523972c7a5d06a000000⟩,⟨20,0x1ed7f2946bb767ab647e000000⟩,⟨34,0x309d058e3ad5c5e36c78000000⟩,⟨28,0x2499bac1f44ce3f252a6000000⟩,⟨11,0xd919067a72198bcac26000000⟩,⟨6,0x736c6a4c2d21c2451a8000000⟩,⟨6,0x71578f7331eb3312bc6000000⟩,⟨6,0x6f48fc84fc8cc92eedc000000⟩,⟨6,0x6d40a8524dbcf64264a000000⟩,⟨3,0x35df25add40efe49e66000000⟩,⟨3,0x355f63fe12232dabf0a000000⟩,⟨4,0x4664740081e0b96f56e000000⟩,⟨3,0x343848d903b2d913290000000⟩,⟨3,0x33bb1674f2af29fc4aa000000⟩,⟨4,0x443804a9aa333242632000000⟩,⟨4,0x435c9adb3642d67782a000000⟩,⟨3,0x31f68b46abbed69ac1e000000⟩,⟨5,0x523799c17ab7afc4b1e000000⟩,⟨6,0x60eff36539b9a5434d0000000⟩,⟨6,0x5f145298bb70d2c808e000000⟩,⟨8,0x7bec2b67deee9d1beac000000⟩,⟨8,0x78b72b982159efc548c000000⟩,⟨7,0x6709b6b8fd035d42ac0000000⟩,⟨4,0x39cf167077aeefad4c6000000⟩,⟨5,0x472df483f8f68f40332000000⟩,⟨7,0x61a7cf1d6569dd945f0000000⟩,⟨5,0x44588e6e70c12ef01e6000000⟩,⟨3,0x2873554e1ee86acf35e000000⟩,⟨6,0x4fa91d1491ac68992de000000⟩,⟨13,0xa7041be83dc66e4a444000000⟩,⟨21,0xfe2328176a92b8b2252000000⟩,⟨29,0x140a73405781df4f6aca000000⟩,⟨45,0x1b105deb7d93676c629e000000⟩,⟨64,0x1ef4ab954199ef8f07e0000000⟩,⟨44,0x10cda10ac369030bd376000000⟩,⟨62,0x126ba7d39d75ba78da40000000⟩,⟨33,0x7a33a22573c6b3dac10000000⟩,⟨42,0x7dbd9a691539f95e146000000⟩,⟨87,0xadc1f6a2cd3b78b19ba000000⟩,⟨251,0x825fac6c91e370cb116000000⟩,⟨47,0x636220a698b5b3fbc000000⟩]
theorem pvG:prQ.sound pvE=true :=Kq
theorem prj:pvh prQ 15046 ouZ:=pvq pvG Kq
def pvH:List Block:=[⟨11,0x11b39d06cf2f25e8595e000000⟩,⟨19,0x1d56d54ce73116eae5b5000000⟩,⟨35,0x321993dfd8d279dd2168000000⟩,⟨27,0x2351d79c5d1e4122dba7000000⟩,⟨11,0xd985141baae0669dd7a000000⟩,⟨7,0x86b271b02b2b271ff8f000000⟩,⟨5,0x5e76dfbbf457e787817000000⟩,⟨7,0x81d5332b50c3cb215cb000000⟩,⟨5,0x5b07ab85cbc084a028b000000⟩,⟨4,0x47cf56b72e65ef88bd2000000⟩,⟨3,0x3545415187521813435000000⟩,⟨3,0x34c54ffea4360c59e00000000⟩,⟨3,0x34462022391c390f40b000000⟩,⟨3,0x33c7b138a5ebf8c8856000000⟩,⟨4,0x4446e1a06ce031ac892000000⟩,⟨4,0x43693936eae873cafc2000000⟩,⟨3,0x31fe850411b400ee6a9000000⟩,⟨5,0x524206ed85bb56dee6b000000⟩,⟨6,0x60f7acf17fbffe1a3ad000000⟩,⟨6,0x5f16c06b4baba3251d9000000⟩,⟨7,0x6c97dfc5ebd42d2bee3000000⟩,⟨9,0x87f77f91495e424f7c5000000⟩,⟨7,0x66f4a3c36da9df13f33000000⟩,⟨4,0x39bf9dc5a32d60589b6000000⟩,⟨4,0x38f80c95ef5d39434e6000000⟩,⟨7,0x61d6f441e861b846c1e000000⟩,⟨6,0x52015090bbc8bbae271000000⟩,⟨3,0x285df0c928234faf4e9000000⟩,⟨5,0x4258990c839dedac62b000000⟩,⟨13,0xa72113e1db5f39156b2000000⟩,⟨21,0xfe0dd74283dc79da421000000⟩,⟨28,0x135884b2491f75d992d6000000⟩,⟨44,0x1a7aa98063bb3caa564e000000⟩,⟨62,0x1e050ce31ad81a6aa5ed000000⟩,⟨42,0x1014667f33b61b49b687000000⟩,⟨60,0x11df031842767dee91a6000000⟩,⟨32,0x765dff67c5426b1e510000000⟩,⟨39,0x749bfcb620e5dd159fd000000⟩,⟨81,0xa20084ce34f0c7c31df000000⟩,⟨220,0x7513d5da89893e0b286000000⟩,⟨37,0x507ba82fad43fa994000000⟩]
theorem pvI:prR.sound pvH=true :=Kq
theorem prk:pvh prR 15046 ouZ:=pvq pvI Kq
def pvJ:List Block:=[⟨12,0x134ca7cf880585a6b244000000⟩,⟨20,0x1ed6375a71748110785c000000⟩,⟨36,0x3376e32e10e5edad5bfc000000⟩,⟨28,0x2497781e6a5b70f88544000000⟩,⟨11,0xd95f1a9c059646edff4000000⟩,⟨7,0x86b6032715f70f66598000000⟩,⟨5,0x5e85b78078fe20a5ed4000000⟩,⟨7,0x81fa2899cec3e909d98000000⟩,⟨6,0x6d3edce15c2968ba704000000⟩,⟨3,0x35e17b3c8b6dce79cd4000000⟩,⟨3,0x3563ba7a16d3e3ae664000000⟩,⟨4,0x466d292e197eadb95b4000000⟩,⟨3,0x3440dd863a4d97f49a0000000⟩,⟨3,0x33c54dee33fc9625f84000000⟩,⟨4,0x4447ffbfc763857852c000000⟩,⟨4,0x436f0ccaf3e0022d93c000000⟩,⟨4,0x4297a5c399457e5e7cc000000⟩,⟨4,0x41c1c9c5400f40664dc000000⟩,⟨6,0x6115101c6dbbe452c78000000⟩,⟨7,0x6eee5dd472a3e9d4794000000⟩,⟨7,0x6c7362c4a8299ba2bb0000000⟩,⟨9,0x87d7e2a1c3a6e87bf20000000⟩,⟨7,0x66e69bed11ce1aa6d30000000⟩,⟨4,0x39bb4c6e5a6c4c4b4fc000000⟩,⟨4,0x38f62eec404d321598c000000⟩,⟨7,0x61d906966515d3e0350000000⟩,⟨6,0x5207dcfdb65fea470ec000000⟩,⟨3,0x2862aa28ef288dc4d94000000⟩,⟨6,0x4f85ee9205eed7b2670000000⟩,⟨13,0xa6acdc0e4eb04cf853c000000⟩,⟨20,0xf1c74a7ec74d113b724000000⟩,⟨28,0x135e1f01f3438ae7b26c000000⟩,⟨43,0x19ef6104796f0cec7f6c000000⟩,⟨61,0x1d9fe31e65966e8e582c000000⟩,⟨41,0xfb6752f68da759433d8000000⟩,⟨57,0x10fb2b755294d1ca3450000000⟩,⟨30,0x6efc51145e854057158000000⟩,⟨36,0x6bbbd84c602641a7c74000000⟩,⟨74,0x942ca518c28dfbd0b68000000⟩,⟨187,0x65784cfab1a3596bffc000000⟩,⟨29,0x3e29cec2204ed589c000000⟩]
theorem pvK:prS.sound pvJ=true :=Kq
theorem prl:pvh prS 15046 ouZ:=pvq pvK Kq
def pvL:List Block:=[⟨13,0x14e9b3bd43b3e32ea28a000000⟩,⟨22,0x21eb5964286a105355f8000000⟩,⟨38,0x365443d7932d8815d382000000⟩,⟨29,0x25f0463a9359b010208c000000⟩,⟨12,0xed4c7b3a48fb4bcadc6000000⟩,⟨7,0x86bcf6eb680802ac786000000⟩,⟨6,0x71593bdd9e65c15c93c000000⟩,⟨7,0x81c2dcab1abea48c128000000⟩,⟨6,0x6d1d71b8ed5e86d19ca000000⟩,⟨3,0x35d509080113db8fd66000000⟩,⟨3,0x3559d791531f7e26456000000⟩,⟨4,0x466399c9aebdc8c0912000000⟩,⟨3,0x343c251e1d55b744614000000⟩,⟨3,0x33c27560a56993bd286000000⟩,⟨4,0x4446c65c3e2eb478f5e000000⟩,⟨4,0x437055eb56c170b4046000000⟩,⟨4,0x429afbe3981bc15696e000000⟩,⟨4,0x41c6b9723fddd6e5cd6000000⟩,⟨7,0x712051cd8a706390060000000⟩,⟨6,0x5ef8e7536c011207e42000000⟩,⟨7,0x6c7f0d64f740310a764000000⟩,⟨9,0x87e261fb85b3d189ae4000000⟩,⟨7,0x66e8a90072249e03524000000⟩,⟨4,0x39b93535c367afbcaa6000000⟩,⟨4,0x38f143e4b4ebbdc92ce000000⟩,⟨7,0x61c88e3a5db57adffcc000000⟩,⟨5,0x44671484816b7505a0e000000⟩,⟨4,0x35dd0379c6624ad3dee000000⟩,⟨5,0x42435dc240397ec6d16000000⟩,⟨13,0xa6cd665fd6b60c82b08000000⟩,⟨19,0xe5d0daefba3a6e2b248000000⟩,⟨27,0x12aef8a5e5646bb3e5ba000000⟩,⟨41,0x18aec96dcc27b2184594000000⟩,⟨55,0x1aa6c1e7e3442943559c000000⟩,⟨36,0xdcc9a593250df047be6000000⟩,⟨50,0xee8cbbe891d35084f5a000000⟩,⟨25,0x5c957ef38e8256771e8000000⟩,⟨31,0x5cd2f7fed2c20ba41fc000000⟩,⟨60,0x783d6ce754e8a5530ce000000⟩,⟨144,0x4ffa5917c7c35c9c138000000⟩,⟨22,0x30223371129f7eace000000⟩]
theorem pvM:prT.sound pvL=true :=Kq
theorem prm:pvh prT 15046 ouZ:=pvq pvM Kq
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
def pv4:List Block:=[⟨225,0x16a1ab09461ac53f50bd2000000⟩,⟨358,0x228278bd2696e3f1e616e000000⟩,⟨656,0x3aa1a1320b4bf9feca540000000⟩,⟨506,0x295762ac8fd1de1276002000000⟩,⟨209,0x10217429ff4eb3fbf7464000000⟩,⟨123,0x93de646cd43b15df4cf2000000⟩,⟨99,0x74e1b39cb1d10269a768000000⟩,⟨125,0x90e3a36b11e51025bf18000000⟩,⟨102,0x7407aa35d958d100d5ca000000⟩,⟨60,0x43569753628d5ed9abb6000000⟩,⟨60,0x42aa6bc4dc2dbc53127a000000⟩,⟨60,0x41ff484a31785a4fcfae000000⟩,⟨61,0x426a7b055526072412ec000000⟩,⟨61,0x41bbbfe764e4e0f01ed6000000⟩,⟨62,0x421da44e94d4c3f1c8b6000000⟩,⟨80,0x5448404201c491375b60000000⟩,⟨62,0x4086f4a468d3328c4a00000000⟩,⟨80,0x523f48682ceef17045a0000000⟩,⟨118,0x773f8fdf128d701416ea000000⟩,⟨120,0x76c564949649de45cab0000000⟩,⟨130,0x7ddc9274a0df07768ec6000000⟩,⟨161,0x97e2c1b2c3aa2bba2d80000000⟩,⟨125,0x72ec9650f1f1f16882da000000⟩,⟨78,0x4666afda4f58cf3af800000000⟩,⟨78,0x45673d4be9e7583b624e000000⟩,⟨128,0x6fc08b0f702b57e7ff00000000⟩,⟨100,0x5579cfda55d8b10b7832000000⟩,⟨61,0x335c25dd2d762b717062000000⟩,⟨102,0x549281de44f39c27f7c4000000⟩,⟨239,0xbfd84f246de0cce4bca0000000⟩,⟨376,0x11c5a86d71831e1141b48000000⟩,⟨520,0x1678c298033cf36b29eb8000000⟩,⟨796,0x1df6a3d21412871b6489a000000⟩,⟨378,0xc7951e8b54c32e95a310000000⟩,⟨228,0x328a7af5e84e9b3025e6000000⟩,⟨541,0x65343b8a2cf0b9ffc4aa000000⟩,⟨980,0x7f2469a9cfdf2e043fbe000000⟩,⟨167,0xfb276920ccbc5f8821c000000⟩,⟨980,0x4151e1c43e5f03a2e94e000000⟩,⟨980,0x1f92622f86891345988e000000⟩,⟨980,0xba95d0043aef9ef8ece000000⟩,⟨660,0x22e720085ec5aa3cd5b000000⟩,⟨559,0x3955451684e9d0db28000000⟩]
theorem pv5:prU.ouY 6499 pv4=true :=Kq
theorem prn:psl 6499 prU 1000 ouZ:=puS pv5 Kq
def pv6:List Block:=[⟨241,0x183ded3cabb2eafb1b45f800000⟩,⟨388,0x25667ac8a01aba9547193e00000⟩,⟨714,0x3fcd63a4920bd820b8a0fa00000⟩,⟨556,0x2d6bc00c34dd05dd62f80e00000⟩,⟨232,0x11e78ef14c14a9fe28fece00000⟩,⟨136,0xa37caa0fae744e6f0f55e00000⟩,⟨110,0x81de66f09e6841096b9a000000⟩,⟨140,0xa245a812a29298147bfb400000⟩,⟨114,0x81ac554af8a74778de49400000⟩,⟨66,0x4a1335361b0bd588afa0800000⟩,⟨68,0x4b8f71c03d92c0aa3760200000⟩,⟨68,0x4acb8fd16e5be5693ef0400000⟩,⟨68,0x4a091ca76539b4a9e327e00000⟩,⟨69,0x4a5a87792edffc972d28800000⟩,⟨69,0x499549cca1b116385eae200000⟩,⟨90,0x5ed45b402e257efe4c9ce00000⟩,⟨71,0x49e6709916ac65b233bca00000⟩,⟨91,0x5d8dfddeb0b960faf068a00000⟩,⟨134,0x8768e965c80bb65e362ea00000⟩,⟨136,0x869aad50a0a53d4e1519e00000⟩,⟨149,0x90408ce945a83415fceee00000⟩,⟨184,0xad92be7034d2988e4f94600000⟩,⟨143,0x8379ac9ca81fe51adc27c00000⟩,⟨90,0x513c7f485035b341e229600000⟩,⟨90,0x50156ee93cac4a220f66e00000⟩,⟨148,0x8137dcbd2926e62bc6ba600000⟩,⟨116,0x6328017231883c4f272b000000⟩,⟨71,0x3bc827f6d0784626b5d5600000⟩,⟨119,0x62ab3315696ff9a37e79e00000⟩,⟨280,0xe0be1a6969c350e7c61be00000⟩,⟨443,0x14efe853c26f8df483c62a00000⟩,⟨622,0x1ae00c189819ee0af8c74800000⟩,⟨483,0x12f6222d2c904f1d59025000000⟩,⟨324,0x56cde3946b31456568c5c00000⟩,⟨474,0x6d9c06f4be882e749363b00000⟩,⟨613,0x72ab3370a0b1898e7ced000000⟩,⟨980,0x82eeec7d82c76b157a84000000⟩,⟨333,0x206f2a3c31e3a87accff500000⟩,⟨980,0x4405f8a6ed555d5400a5400000⟩,⟨980,0x254ff0a80ffa22f10dd8c00000⟩,⟨980,0x118c76007a2451a5f598400000⟩,⟨980,0x644eefec3463a3cd583c00000⟩,⟨309,0xaff5e222fd49b5cd77400000⟩,⟨980,0x800e18c373dc4239aec00000⟩,⟨15,0x1a3b98069e78d6000000⟩]
theorem pv7:prV.ouY 6499 pv6=true :=Kq
theorem pro:psl 6499 prV 1000 ouZ:=puS pv7 Kq
def pv8:List Block:=[⟨213,0x156c7919ae4a4ffd7238a000000⟩,⟨339,0x20acd807d163cde0069ba000000⟩,⟨617,0x3724d055f55624a8cbe40000000⟩,⟨475,0x26cfe2ef869afdf588666000000⟩,⟨197,0xf34771f1e4e06c06be6a000000⟩,⟨115,0x8a3ef9ce588e5e0b2832000000⟩,⟨93,0x6dcb23c0e40d0550f3b6000000⟩,⟨117,0x879b828cbd08c725bc40000000⟩,⟨95,0x6c10665ec5cadf946f0e000000⟩,⟨56,0x3ed9a6fbbc523c6c603c000000⟩,⟨56,0x3e393efeae0472bec6dc000000⟩,⟨57,0x3eb1e9aa1acc4334daf6000000⟩,⟨56,0x3cf859c24f9c9cff8ec4000000⟩,⟨57,0x3d6d2d10a389431c4564000000⟩,⟨58,0x3dda63abd07737d3f940000000⟩,⟨74,0x4df802144b8b6576f41a000000⟩,⟨59,0x3d688c68173d35ec46c6000000⟩,⟨75,0x4d19b38db8a2ea2614c8000000⟩,⟨110,0x6f26a99b87380fba413c000000⟩,⟨111,0x6ddc14e662cea8094da8000000⟩,⟨122,0x761c9eec9d7c8cb17c1c000000⟩,⟨149,0x8c8f398a8c7fd361ea8a000000⟩,⟨116,0x6aa85272e122690a37a6000000⟩,⟨73,0x41e4621c63a7e0e3009a000000⟩,⟨72,0x40119b5dfbe332c978ac000000⟩,⟨120,0x68c4f01c62b7454022f4000000⟩,⟨93,0x4f7c158b7e8eb94d1966000000⟩,⟨56,0x2f25eadf56c21e453304000000⟩,⟨95,0x4ec490b612ddbd177250000000⟩,⟨221,0xb1679b53f28978771d6e000000⟩,⟨349,0x107f5b23bf4c2c55cb30e000000⟩,⟨482,0x14d477d8e4328cb005982000000⟩,⟨736,0x1bb4dee3a99c5fbbc7e90000000⟩,⟨980,0x1de7efa42d28f7b01c06a000000⟩,⟨55,0x175f711c15fd53dbf28a000000⟩,⟨698,0x10b253d9be587635eb35e000000⟩,⟨969,0x12038f7123dab6a3dc744000000⟩,⟨497,0x72f72bb1a5c55d649ab4000000⟩,⟨622,0x7472236207416eca4194000000⟩,⟨980,0x824b70d0d6f224946392000000⟩,⟨274,0x1a7472d7036ead133f88000000⟩,⟨980,0x41d168e571bb7e52abd6000000⟩,⟨980,0x1f2d5060c694dd8ab17e000000⟩,⟨980,0x9b527240d96b125dfe6000000⟩,⟨216,0x841bc384a96d7176dc000000⟩,⟨501,0x443823eeaf8494bd18000000⟩]
theorem pv9:prW.sound pv8=true :=Kq
theorem prp:pvh prW 1000 ouZ:=pvq pv9 Kq
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
def pwa:List Block:=[⟨262,0x1a5ab584b9fea96bbb26b000000⟩,⟨407,0x273cbb4efa716c487399a000000⟩,⟨711,0x3f9309c8313fb7c5da281000000⟩,⟨519,0x2a6a40c8eecf59f878240000000⟩,⟨207,0xffa312e1c2d07e876ccb000000⟩,⟨120,0x904507f08223ec4538f4000000⟩,⟨96,0x715759f2461c93abed10000000⟩,⟨120,0x8b1558ed2d2384e897b4000000⟩,⟨95,0x6c107552476797035e32000000⟩,⟨56,0x3edae6e955d3f8b69dcc000000⟩,⟨56,0x3e3a44c76e4f2e94058c000000⟩,⟨56,0x3d99a2a586ca64716d4c000000⟩,⟨56,0x3cf900839f459a4ed50c000000⟩,⟨56,0x3c585e61b7c0d02c3ccc000000⟩,⟨56,0x3bb7bc3fd03c0609a48c000000⟩,⟨72,0x4bdba088b78a0dc4aab4000000⟩,⟨56,0x3a4892cdbf0c8128488c000000⟩,⟨71,0x48fe3837f360a97a663d000000⟩,⟨104,0x69193d8c7b708b50832c000000⟩,⟨104,0x66ef3827385d69aa2cec000000⟩,⟨112,0x6c6ea688849f7ca25b48000000⟩,⟨136,0x804b1e6cd65302253c1c000000⟩,⟨103,0x5eb35cb96a158768b774000000⟩,⟨64,0x39c61aba1e2e1c663c20000000⟩,⟨64,0x38f44c2fcb3787532c20000000⟩,⟨104,0x5acd814aa54851f47f94000000⟩,⟨80,0x4460294040d5c8b67028000000⟩,⟨48,0x2869243ecf142238c418000000⟩,⟨80,0x4253a4e6716d5406c828000000⟩,⟨183,0x92e84ba0d4886cb14343000000⟩,⟨280,0xd3ce83771d4ed7e43604000000⟩,⟨367,0xfddcdfa9b687f1d1b4c6000000⟩,⟨519,0x139005abc932eef79bba9000000⟩,⟨647,0x13ab9225e8668f6665b88000000⟩,⟨980,0x1afa2721b137868a7c419000000⟩,⟨123,0x2d8be091cc3b6db1247a000000⟩,⟨258,0x4cafedb9a946e764f908000000⟩,⟨137,0x1fb15e535e3de9fa9300000000⟩,⟨176,0x20ee46dee6131ad67b38000000⟩,⟨375,0x2eac702e6476691cf170000000⟩,⟨980,0x2423da68126e806e02d6000000⟩,⟨249,0xe360fbca4a48955e14000000⟩,⟨435,0x2c74b6e37ba6f1bbd6000000⟩]
theorem pwb:prX.sound pwa=true :=Kq
theorem prq:pvh prX 1000 ouZ:=pvq pwb Kq
def pwc:List Block:=[⟨290,0x1d2b9cafbc897b51ec234800000⟩,⟨450,0x2b61756819dfa9ee22b92800000⟩,⟨785,0x4630f6fbdbadede2bdc5b800000⟩,⟨574,0x2ee97b3b378c81c80872a800000⟩,⟨229,0x11acf414fd7d33afe0a95000000⟩,⟨133,0x9fe4f4f3619e1b0834ba800000⟩,⟨106,0x7d24485d03c5fd1497c5800000⟩,⟨132,0x98fe58811773aa9cf2c9000000⟩,⟨106,0x78933e05b5491cb12c37800000⟩,⟨62,0x459517587441920d35aa800000⟩,⟨61,0x43c7f1477f3884ed8a07000000⟩,⟨62,0x4433b5bf2dd4fe42c589800000⟩,⟨62,0x438195337ab951f18aef800000⟩,⟨62,0x42cf74a7c79da5a05055800000⟩,⟨62,0x421d541c1481f94f15bb800000⟩,⟨79,0x533c0f327a7caf305800000000⟩,⟨62,0x40883ba491d38e544a44800000⟩,⟨79,0x5137e3a2750189f90a6c800000⟩,⟨115,0x7435c3370168b81f8a8f000000⟩,⟨115,0x71d0ede1f791b4109a84800000⟩,⟨123,0x77159500be68b40213ec000000⟩,⟨150,0x8d84bf7ad49dd475bdb8800000⟩,⟨115,0x69bd486a02e45401d296800000⟩,⟨71,0x40165d08aafdc3c11105000000⟩,⟨70,0x3e4a9ad9e65f15e0a1a4800000⟩,⟨115,0x64691005c07736f02716800000⟩,⟨88,0x4b380f9a93052e671a8a000000⟩,⟨53,0x2ca041313d980205c39f800000⟩,⟨89,0x49cb4f4092cc31469fe4000000⟩,⟨203,0xa2f3c579d176d33038a5000000⟩,⟨308,0xe8fe4afde2f3fb5c2b75000000⟩,⟨406,0x118e430e1a15098025c86800000⟩,⟨574,0x15a35ff03c9860b83be4e800000⟩,⟨715,0x15bd7a6ebb54ae08878d6800000⟩,⟨424,0xa2907e653b41d56ce346000000⟩,⟨512,0x98ee4ffb0b316018f780000000⟩,⟨229,0x350afab503c3d8a3fa51800000⟩,⟨256,0x300f44dbf6fe7945ab40000000⟩,⟨415,0x34b4db68ae4a45448649800000⟩,⟨485,0x161745e53d00ddde9d8f800000⟩,⟨9,0x1ee7da6fa338048f4000000⟩]
theorem pwd:prY.sound pwc=true :=Kq
theorem prr:pvh prY 1000 ouZ:=pvq pwd Kq
def pwe:List Block:=[⟨3,0x4d242b68984203c0649100000⟩,⟨6,0x94196caf0f7524fc87ee80000⟩,⟨10,0xe482ec72cac68b8550c580000⟩,⟨7,0x9254f8c876657062a41d80000⟩,⟨3,0x3b474e2271a53c7b366e00000⟩,⟨2,0x265fbce13c2907dad5d780000⟩,⟨1,0x12d7ede07fcc93c9a03000000⟩,⟨2,0x24fffaa0c309474baae880000⟩,⟨1,0x12280cc0433cb3820ab880000⟩,⟨1,0x11ed6c602f0cbe14d8e600000⟩,⟨1,0x11b2cc001adcc8a7a71380000⟩,⟨1,0x11782ba006acd33a754100000⟩,⟨1,0x113d8b3ff27cddcd436e80000⟩,⟨1,0x1102eadfde4ce860119c00000⟩,⟨1,0x10c84a7fca1cf2f2dfc980000⟩,⟨1,0x108daa1fb5ecfd85adf700000⟩,⟨2,0x206b731f2f4a1ac3c67680000⟩,⟨1,0xfddc8ff795d1d3e187f80000⟩,⟨2,0x1f0bb0deb62a5a349b8780000⟩,⟨2,0x1e212f5e656a847fd43d80000⟩,⟨1,0xeb8a71f146d521c1f6300000⟩,⟨1,0xe7e06bf003d5caeed9080000⟩,⟨1,0xe43665eec0d6741bbbe00000⟩,⟨2,0x1bd6eb9d9b8aee3be20480000⟩,⟨1,0xd93853eaf7d86fa264680000⟩,⟨1,0xd58e4de9b4d918cf47400000⟩,⟨3,0x26aaec5b58c8f417b26d00000⟩,⟨4,0x3059cb38b1172ed189b900000⟩,⟨5,0x374925951725e86d0b2700000⟩,⟨7,0x43c8180d6a239b14e31400000⟩,⟨9,0x46a8bac26d4309d28e7800000⟩,⟨6,0x24ccf648bc6937aff24f80000⟩,⟨6,0x1c8e68c5e5aab454f0b580000⟩,⟨3,0xb2fbf51e24de8e857c100000⟩,⟨3,0x9201bf12c9e4811975a80000⟩,⟨6,0xc114dc0382dad9eed8180000⟩,⟨6,0x3d2c03d616f2a43ebe780000⟩]
theorem pwf:prZ.sound pwe=true :=Kq
theorem prs:pvh prZ 1000 ouZ:=pvq pwf Kq
def pwg:List Block:=[⟨243,0x1871400062a9b6f3c0ba4780000⟩,⟨388,0x2566ba6352fb8f0fee0f1880000⟩,⟨712,0x3fa271e957c023fc4cb33000000⟩,⟨552,0x2d19557ea7d4e23992342c00000⟩,⟨228,0x1198e0251c427bafe7d88580000⟩,⟨134,0xa11afd04ffdd9582966be00000⟩,⟨110,0x81de7d41a35f25baa019080000⟩,⟨137,0x9ec7a7a0301328b10f6c400000⟩,⟨111,0x7e42ea98c530323bcd15c00000⟩,⟨66,0x4a1289709b4febe3f874180000⟩,⟨66,0x4954c4cfdc05409459bd000000⟩,⟨66,0x48983a3d85c1a7730197e80000⟩,⟨67,0x48f234c2ec0d7a74d0f5000000⟩,⟨67,0x4832763c6d604586f388f80000⟩,⟨68,0x4883899061c68343b82a480000⟩,⟨88,0x5cb647d795e94ae018e8400000⟩,⟨68,0x46c65fed5b5f30f24c03780000⟩,⟨89,0x5b8008d50d28e73dee49e00000⟩,⟨131,0x845e4c7c98d15d2ca727280000⟩,⟨132,0x82a0831c33b9480a86d8f80000⟩,⟨144,0x8b65259deaa2c6805e02800000⟩,⟨177,0xa6f75bc4292577b31437400000⟩,⟨139,0x7fcae26067e08b19c3aa080000⟩,⟨86,0x4d9ebf6a5eccb569182d000000⟩,⟨86,0x4c86dfe90e6273112cad580000⟩,⟨143,0x7cdabc1d0637d6fb51cac00000⟩,⟨111,0x5ee0f55a62c41d1b14da400000⟩,⟨68,0x39413906d4b72ee31ea0e80000⟩,⟨114,0x5e85171eeb4007ab2af7400000⟩,⟨266,0xd58496f2c6088e846745d80000⟩,⟨422,0x13f21238b60a256f9614b680000⟩,⟨585,0x1946f3ffb662b0bb59150400000⟩,⟨635,0x18818d8456cd4e90dbd99380000⟩,⟨189,0x317758f511efdaacb98af00000⟩,⟨453,0x68bcacde4d7d2ff2002c900000⟩,⟨583,0x6d0d40a5f6e7413aa0e9600000⟩,⟨980,0x8179ff2054214c6629c6900000⟩,⟨265,0x197649401bda459f10efc00000⟩,⟨980,0x4303845fa4dcd8ab32ceb00000⟩,⟨980,0x2346153c0b787b521dd6f00000⟩,⟨980,0xfa267808d14cc7b8d55300000⟩,⟨980,0x5262aa871d072136c99700000⟩,⟨181,0x591b74db64de06bcf1700000⟩,⟨980,0x92eeca02c13f3d3b5e700000⟩,⟨397,0x18c3be3385ea2f42e600000⟩]
theorem pwh:pr1.ouY 6499 pwg=true :=Kq
theorem pru:psl 6499 pr1 1000 ouZ:=puS pwh Kq
def pwi:List Block:=[⟨163,0x10654d1478d261533f0f3800000⟩,⟨262,0x194194def4b5cd49148558c0000⟩,⟨483,0x2b29e4f010412872dafc5e80000⟩,⟨375,0x1ea2f8da60851ce06124d5c0000⟩,⟨156,0xc0a7f6365d16d8e21af0c00000⟩,⟨92,0x6e9cba557c55ad68e4c2dc0000⟩,⟨75,0x588ccdf867afb037c7efa00000⟩,⟨94,0x6cf39c84687ac828cebc040000⟩,⟨77,0x5795d6f15afdb01784e7c00000⟩,⟨45,0x328031254115055e729b800000⟩,⟨45,0x31ffe2b95eb7bd44af84340000⟩,⟨46,0x32989e3604b0d8f81683a00000⟩,⟨46,0x32146b26e39a8b37365d380000⟩,⟨46,0x31912b58ab08d51d84b4580000⟩,⟨46,0x310eddae5c8fdcffa8b69c0000⟩,⟨61,0x4046c83cd91470b01036d00000⟩,⟨47,0x30ec816d8d70e5ebbc07180000⟩,⟨62,0x3fbec3c265ddf3ead85d200000⟩,⟨90,0x5af2185a2890786f04efb40000⟩,⟨92,0x5b0c6f4531c6a878464a940000⟩,⟨99,0x5fd7a58a17c693b9f27b2c0000⟩,⟨124,0x74fa26c1b4d086261edf0c0000⟩,⟨96,0x58428d1342a3917b81f7d00000⟩,⟨60,0x362845b1367007cff373080000⟩,⟨61,0x3646d5e9f99c06fd0c5c6c0000⟩,⟨99,0x566d7a4c24e16a998657240000⟩,⟨78,0x42aa80775344ed80a5fe940000⟩,⟨47,0x2791f9d92f0d2ea3bcb5980000⟩,⟨80,0x4253bbd7043ceb3f27f9980000⟩,⟨186,0x954c8d70682878703102280000⟩,⟨297,0xe09a49fd697821c7e2ffec0000⟩,⟨414,0x11e32ca202a2b17bd6034bc0000⟩,⟨644,0x183bad61e799e60ade50d940000⟩,⟨929,0x1c21c4d92ce179ff0a244e80000⟩,⟨644,0xf660ff41257ef8b5c890340000⟩,⟨918,0x110d11633a95009ae40f4200000⟩,⟨482,0x6f73f9b715fa697909d0d40000⟩,⟨612,0x728592118fd18de0389a280000⟩,⟨980,0x8250610510e13c9ce8271c0000⟩,⟨281,0x1b281b93c72b97337751e40000⟩,⟨980,0x41faa178fae58148a895f00000⟩,⟨980,0x1ea3c1f737a855af2cb8cc0000⟩,⟨690,0x627b079e47f066578ead80000⟩,⟨85,0x1165aea1840e061b20440000⟩]
theorem pwj:pr2.sound pwi=true :=Kq
theorem prv:pvh pr2 1000 ouZ:=pvq pwj Kq
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
def pwk:List Block:=[⟨211,0x153923c4cc92b4cece5a5700000⟩,⟨336,0x2063add6899f63dea2f4f400000⟩,⟨614,0x36e0d52f0feddc12b267dd00000⟩,⟨472,0x26908484846adc64ee8b6200000⟩,⟨195,0xf0cf203a5c067003627c300000⟩,⟨114,0x890e8a51a8cd437919e2900000⟩,⟨93,0x6dcd3294824ef8d40b2a900000⟩,⟨117,0x879a3fe559f8e41f2cdef00000⟩,⟨94,0x6aeb9bf886c737c18efe400000⟩,⟨55,0x3dbb050efddcfdb50074f00000⟩,⟨56,0x3e3a753b8b7dfb8059d7200000⟩,⟨56,0x3d9a0e0ab97df50cb8ca200000⟩,⟨57,0x3e0fe63060d2c6b2c86f500000⟩,⟨57,0x3d6ba8f0547057bbb5e8e00000⟩,⟨57,0x3cc865f6caaf39672326a00000⟩,⟨74,0x4df74219dbb84e91bc84100000⟩,⟨58,0x3c5deb147ca6c0a9c189c00000⟩,⟨75,0x4d19ff6b8de280a2f7f1b00000⟩,⟨109,0x6e247a74f0ab213ebeb9700000⟩,⟨111,0x6ddc34426ef86af7e806200000⟩,⟨121,0x7524630c4fd9fc458cbe400000⟩,⟨149,0x8c8d912c33b78e3dd729700000⟩,⟨115,0x69baed3306a719c710ab700000⟩,⟨72,0x40fde00e0f5b90e2de02e00000⟩,⟨72,0x4012b31fa64f4a619061e00000⟩,⟨119,0x67e78a05899161a6ef4dc00000⟩,⟨93,0x4f7dcf5717040a2a46ff100000⟩,⟨56,0x2f2624ed6d1c05d1cb98a00000⟩,⟨94,0x4df1640b7b8f96a85960800000⟩,⟨221,0xb16897358659b3c96513100000⟩,⟨348,0x1072c7069dd82850bc0a2d00000⟩,⟨480,0x14bdb25369f4351fde7e1800000⟩,⟨734,0x1ba0dbeee09ebfe58d3fed00000⟩,⟨980,0x1de51c8c2a80c6c9398a5500000⟩,⟨53,0x1683c14c4c669c1df0e0800000⟩,⟨697,0x10abed7a7ef9dd1acd38fe00000⟩,⟨969,0x12038983535fbe19c50b8200000⟩,⟨498,0x733138606df02f19172e700000⟩,⟨623,0x749e7d67a5d57bf73d12300000⟩,⟨980,0x825c2c22212a783ba0a2900000⟩,⟨278,0x1adbebef6cde72051a17a00000⟩,⟨980,0x41e5a805adc71e56434db00000⟩,⟨980,0x1f6269c59a5d64e5811b700000⟩,⟨980,0x9ecf3264f88f601945b300000⟩,⟨237,0x95af8136375c58f14e700000⟩,⟨506,0x44de4832c4f2a50e60300000⟩]
theorem pwl:pr3.sound pwk=true :=Kq
theorem prw:pvh pr3 1000 ouZ:=pvq pwl Kq
def pwm:List Block:=[⟨211,0x15390cab084b2b65cf5cb600000⟩,⟨336,0x206336568f14089acef51800000⟩,⟨613,0x36c97eb893df73ae5aed1e00000⟩,⟨472,0x2690979e1551e00d87d26400000⟩,⟨195,0xf0cea28ebc2e9c56179fe00000⟩,⟨114,0x890e1cc22532ad7eaf13100000⟩,⟨93,0x6dcccdb5758686617387300000⟩,⟨117,0x8799ba5005c07ff95cfda00000⟩,⟨94,0x6aeb310479c7aa3ddc8ab00000⟩,⟨55,0x3dbac8a0cc55414a7524f00000⟩,⟨56,0x3e3a3a745491a6e5e870400000⟩,⟨56,0x3d99d6ee6586bee5f13a400000⟩,⟨57,0x3e0fb2c2cb6c3d45e7a3900000⟩,⟨57,0x3d6b7b1b0ef6bdf7cdda900000⟩,⟨57,0x3cc83e9760220f30ad42400000⟩,⟨74,0x4df719fef31bd02eef61100000⟩,⟨58,0x3c5dd5650455f14d80dad00000⟩,⟨75,0x4d19f1869ce6b4002820a00000⟩,⟨109,0x6e2485f3bd6b90d26693a00000⟩,⟨111,0x6ddc6b1c01225dfee9b7400000⟩,⟨121,0x7524d61a80d0f17f52df800000⟩,⟨149,0x8c8e7667b33af9807133600000⟩,⟨115,0x69bbe6056cc7cc28b77a600000⟩,⟨72,0x40fe9dc9cedc467a1913c00000⟩,⟨73,0x40f5ba7472b53a4b76dc000000⟩,⟨119,0x67e3dde615c8e0ce5a6e000000⟩,⟨92,0x4ea2728c48bbf9ab6b41200000⟩,⟨56,0x2f2724eba8c744141416400000⟩,⟨95,0x4ec577996a3caf668af9000000⟩,⟨221,0xb1645a5da733dad94ecd200000⟩,⟨347,0x1066e4184b9ecc7071250200000⟩,⟨481,0x14c96ba368f318ef245d6000000⟩,⟨735,0x1baaa4b8a6d9902863334000000⟩,⟨980,0x1de5e9491afd120ac07bf200000⟩,⟨54,0x16f138529ae7b296738da00000⟩,⟨698,0x10b1d85d5fb21d6f66a78e00000⟩,⟨970,0x1207cb02634106229f1ef400000⟩,⟨498,0x732f5439e3fe1f668c87200000⟩,⟨623,0x74a16b92067df5ae50a9300000⟩,⟨980,0x8266adcf82a7f3c3d8d7a00000⟩,⟨279,0x1af60e21fa277709ff79700000⟩,⟨980,0x41e3b7663622f4220d39a00000⟩,⟨980,0x1f5d449835ac5fe736c0200000⟩,⟨980,0x9e54eb889eeb00dbc10a00000⟩,⟨233,0x928248ab508794a0d9100000⟩,⟨505,0x44dc54cef73bde6151900000⟩]
theorem pwn:pr4.sound pwm=true :=Kq
theorem prx:pvh pr4 1000 ouZ:=pvq pwn Kq
def pwo:List Block:=[⟨211,0x1538f53c85a44ba34ccaa940000⟩,⟨335,0x204ab27192d54d63d0059b80000⟩,⟨613,0x36ca04656a299f684291cbc0000⟩,⟨472,0x26905a0461c602ef29055580000⟩,⟨195,0xf0cb1d8c0913e58985ceec0000⟩,⟨114,0x890ba22f794e632fcfd5000000⟩,⟨92,0x6c9ecc0b72536e8fb565a40000⟩,⟨117,0x879cd84a66a6e25cf23a720000⟩,⟨94,0x6aed7904ca7a4731194aa20000⟩,⟨56,0x3ed9ef7ac2bef61e8054780000⟩,⟨56,0x3e3890eb31bd9bf0faea780000⟩,⟨56,0x3d9822b99b33873f66a6780000⟩,⟨56,0x3cf8a468e72fb2586788780000⟩,⟨57,0x3d6c8b02983e0e815baff00000⟩,⟨57,0x3cc94163d89a9d7aeb8c1e0000⟩,⟨74,0x4df857afbb1601cadacb6e0000⟩,⟨58,0x3c5ec0ec3db212397d50ae0000⟩,⟨75,0x4d1b11e41bcea2d9e388ce0000⟩,⟨110,0x6f261391ead3ee140736600000⟩,⟨110,0x6cddd065b956bb711c3b840000⟩,⟨121,0x752645c19ebe2f28182f2e0000⟩,⟨149,0x8c9017e665d04bd3db37e20000⟩,⟨116,0x6aa5cc399c34f59aa9c21c0000⟩,⟨71,0x40169b8c569821651fad720000⟩,⟨73,0x40f66f1d7c98d52c27065e0000⟩,⟨119,0x67e4fe7164d2e591bff1e20000⟩,⟨93,0x4f7c1419646f2702ba582a0000⟩,⟨56,0x2f253797ca274c47aae0980000⟩,⟨94,0x4df009f67e845916220c540000⟩,⟨221,0xb1667bd1b9d3b14bea7dda0000⟩,⟨348,0x1072c7071dc4be9e7a0ca840000⟩,⟨481,0x14c8a200403f27082ec94660000⟩,⟨734,0x1ba0fab353d272aa117b1f40000⟩,⟨980,0x1de78056e8ddc157410c03c0000⟩,⟨55,0x175ede5bf6aaab888529980000⟩,⟨698,0x10b21d7286fddf9511c62ee0000⟩,⟨971,0x120cc9ce73afdd44344510e0000⟩,⟨498,0x732fb3facd5cf951b4b49c0000⟩,⟨624,0x74cf4ad51573f197d444700000⟩,⟨980,0x82618ac4122296d05b069c0000⟩,⟨279,0x1af5b5f9d33b275d1255120000⟩,⟨980,0x41e444d1728212142563ec0000⟩,⟨980,0x1f5e145853285ebf7a428c0000⟩,⟨980,0x9e4dc61c4ea1a006efb6c0000⟩,⟨233,0x924a96951e0a39346fbe0000⟩,⟨504,0x4493e9d782c09d1861d80000⟩]
theorem pwp:pr5.sound pwo=true :=Kq
theorem pry:pvh pr5 1000 ouZ:=pvq pwp Kq
def pwq:List Block:=[⟨210,0x151f88acbaa42065ce894c40000⟩,⟨336,0x206385dd9befc34a25d28700000⟩,⟨612,0x36b257a9754a6a01f7d7da40000⟩,⟨471,0x267bb4cbe3949bc7c579c860000⟩,⟨195,0xf0cf38756977a75e96f7820000⟩,⟨114,0x890d3c6ad3c6fe05d5f6240000⟩,⟨92,0x6c9fae9519409242a59c0c0000⟩,⟨117,0x879d76eb2dcfe89ef9a6ec0000⟩,⟨94,0x6aed937c508d4230aa3cc60000⟩,⟨56,0x3ed9d5f6e14987e6b70b580000⟩,⟨56,0x3e38596bf1da339b5e58d80000⟩,⟨56,0x3d97cdece1bf0eefa968580000⟩,⟨56,0x3cf832fae57d5e558db9d80000⟩,⟨57,0x3d6bfad768021ff7636b9a0000⟩,⟨57,0x3cc894f1e86b33de4f15100000⟩,⟨74,0x4df74ec120ab0a045edf920000⟩,⟨58,0x3c5dd1bbff1bc6f951878a0000⟩,⟨75,0x4d19b4c08d126b3127348c0000⟩,⟨109,0x6e23c2eeb9bf25cd99e03c0000⟩,⟨111,0x6ddb2b3f23cbc153c374100000⟩,⟨121,0x7522f9278fdcd23a04a7880000⟩,⟨148,0x8b9d7deb4f4cd98e89070c0000⟩,⟨116,0x6aa735613047b190ddec6c0000⟩,⟨72,0x40fcbd0de17e6fa988f0380000⟩,⟨72,0x40118b0857d5d23eb456380000⟩,⟨119,0x67e59d98a71dbb2c301de80000⟩,⟨93,0x4f7c531c885cbe45dff0a40000⟩,⟨56,0x2f2544b1835fd20074e9080000⟩,⟨94,0x4deff7abccb388241ada960000⟩,⟨221,0xb165966b5629d8c744c6ee0000⟩,⟨347,0x1066eb340ccf14fab90c7ea0000⟩,⟨481,0x14c957c9e352a0dbb0826120000⟩,⟨735,0x1baa76e5f670d174c0675ae0000⟩,⟨980,0x1de5f0485b01bef61f34b740000⟩,⟨54,0x16f17f3b900f4a00b66afe0000⟩,⟨698,0x10b240c88c55d40ffc064b20000⟩,⟨971,0x120cfe4f620fd4b2f2caa2a0000⟩,⟨498,0x733246f9e6de58d45adb240000⟩,⟨624,0x74d3cbb8d4a4ef2904cbd00000⟩,⟨980,0x826bb6c463b57e797a70340000⟩,⟨280,0x1b1024a0bf3ef3a67414880000⟩,⟨980,0x41e758ab4e77cb8e6265840000⟩,⟨980,0x1f64e8d8954ea0f2ecbb340000⟩,⟨980,0x9eba904fd114f8517d7240000⟩,⟨235,0x94361572cde229da61ca0000⟩,⟨505,0x44d70cb18d8672da63fa0000⟩]
theorem pwr:pr7.sound pwq=true :=Kq
theorem prz:pvh pr7 1000 ouZ:=pvq pwr Kq
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
def pws:List Block:=[⟨210,0x151f70ceacdfefab048c5380000⟩,⟨335,0x204af8094c7f3ece5cecb0c0000⟩,⟨612,0x36b287a0217c64b2cd925980000⟩,⟨470,0x2666bfffa2ba58a177ac77c0000⟩,⟨195,0xf0d0569a3151c80158bfe80000⟩,⟨114,0x890ccfd62b8c38875c8f600000⟩,⟨92,0x6c9ec66ab6b8ba378297480000⟩,⟨117,0x879b9943af1f6b0f4c8ddc0000⟩,⟨94,0x6aeb82eeab01c59d0467bc0000⟩,⟨55,0x3dba7fbbd32c70039d0bb00000⟩,⟨56,0x3e3997149a6b7f9a3557300000⟩,⟨56,0x3d98db9ff986e427eb85b00000⟩,⟨56,0x3cf9114c0a285999a670300000⟩,⟨57,0x3d6cad1147cb783a4c94f00000⟩,⟨57,0x3cc9174b86967f8f5c9e700000⟩,⟨74,0x4df7b191973900cbfb36a80000⟩,⟨58,0x3c5de86187a5ea50b84ab00000⟩,⟨75,0x4d198bca8145b7445166c80000⟩,⟨109,0x6e22fce5d60a63eb3f34e80000⟩,⟨110,0x6cdf074ed28278897b2b600000⟩,⟨121,0x752670cf83940548fc41800000⟩,⟨149,0x8c8eb01ddfd0cb271655080000⟩,⟨115,0x69bad3dbcb5714ccf0ae880000⟩,⟨72,0x40fd6c254c541526a0a3100000⟩,⟨72,0x4011f79322a43d493d88100000⟩,⟨119,0x67e5c2a2991e5698da6b600000⟩,⟨93,0x4f7bf7e3b2e5431edadba80000⟩,⟨56,0x2f24dc3c2da0ca22dc0bf00000⟩,⟨94,0x4deef6abed0fd369a970cc0000⟩,⟨220,0xb098e8bc98c45ebf9e0ee80000⟩,⟨348,0x1072d6f29d1adea9010be680000⟩,⟨480,0x14bd8c9ab18fbaf92a32b400000⟩,⟨734,0x1ba0826a176b01c46b9c46c0000⟩,⟨980,0x1de52b4858ed20794a0ed080000⟩,⟨53,0x16844c123a75418c68e8380000⟩,⟨698,0x10b242aaa751a8a92c5dfa80000⟩,⟨970,0x1208674263a2a7d0d348a100000⟩,⟨499,0x736cf83b835e1db336fa080000⟩,⟨624,0x74cd11785e62aba97ac2e00000⟩,⟨980,0x8265fa9f35fdea182e11080000⟩,⟨280,0x1b1004f146de1b303687b00000⟩,⟨980,0x41ecb8b68699a714a518c80000⟩,⟨980,0x1f7194956bf16e950ad1080000⟩,⟨980,0x9f99fdbf8445aff58c8c80000⟩,⟨241,0x991fa46a60e738ec3a900000⟩,⟨506,0x44d3a56afbeab4e92a280000⟩]
theorem pwt:pr8.sound pws=true :=Kq
theorem prA:pvh pr8 1000 ouZ:=pvq pwt Kq
def pwu:List Block:=[⟨210,0x151f589d10c327746ec5b180000⟩,⟨335,0x204a6cab4a3af7ba714d4740000⟩,⟨610,0x3684c532016b4909bebd51c0000⟩,⟨470,0x26673d5b1733a601a4e31f40000⟩,⟨195,0xf0ce7ca149fc7e4f2cb52c0000⟩,⟨114,0x890a5f49f710f719af22d80000⟩,⟨92,0x6c9c15e774952a97e876680000⟩,⟨116,0x8671a2a924449663831db80000⟩,⟨94,0x6aec318edd2e64abadd6480000⟩,⟨55,0x3dba9330f9e1941a6950000000⟩,⟨56,0x3e396cafc01473469a13300000⟩,⟨56,0x3d9872ebad55f1fea2d1300000⟩,⟨56,0x3cf86ac0b765b8bb7bfb300000⟩,⟨57,0x3d6bc48aa0a1e9be874ee00000⟩,⟨57,0x3cc7efb8dd76f97de0d69c0000⟩,⟨73,0x4ce9f33e6bddb48fed331c0000⟩,⟨58,0x3c5f09ccd240afe2d20c700000⟩,⟨75,0x4d1a9d5add58c2fc1b17780000⟩,⟨109,0x6e23c29a8a8ade375102f80000⟩,⟨110,0x6cdee29bfa3844e6c432e00000⟩,⟨121,0x75253bb670af08773943f00000⟩,⟨148,0x8b9db526118143321c28480000⟩,⟨115,0x69bcc3579e0a7932bee2c80000⟩,⟨72,0x40fe20e689aa03247a3a100000⟩,⟨72,0x40124a5e14af5d175580900000⟩,⟨119,0x67e578a620ecfcc425e1240000⟩,⟨92,0x4ea24a4cf1ed824fe710680000⟩,⟨56,0x2f267883da9079200e58100000⟩,⟨94,0x4df12658a88830ff80deb40000⟩,⟨220,0xb09b905cf842da6536fc180000⟩,⟨347,0x106707b745506c959cfd7d80000⟩,⟨480,0x14bdc09eaf128f3d3d56ac00000⟩,⟨732,0x1b8d9d03e4011acd0af50280000⟩,⟨980,0x1de5367fea7d6b9c2159db80000⟩,⟨52,0x161745d94757216e1a20180000⟩,⟨698,0x10b224fc2ba2a88320043100000⟩,⟨969,0x12030e8cbb7305635e7c83c0000⟩,⟨498,0x73331890831f194982236c0000⟩,⟨624,0x74d2a74c374674bc47a1600000⟩,⟨980,0x826ee56f78b76d896b5ec80000⟩,⟨281,0x1b2a7a68796256146ecf200000⟩,⟨980,0x41f3e7f49e493f6a3192980000⟩,⟨980,0x1f83ac32167e459522f3f80000⟩,⟨980,0xa0e898247b9d195d7c2d80000⟩,⟨249,0xa049219df10c37f661fc0000⟩,⟨509,0x455939670387670852740000⟩]
theorem pwv:pr9.sound pwu=true :=Kq
theorem prB:pvh pr9 1000 ouZ:=pvq pwv Kq
def pww:List Block:=[⟨207,0x14d246af46b567684ec84000000⟩,⟨331,0x1fe84abdf13dfcf2845bf000000⟩,⟨604,0x35fb5e28ac82fd0f25f5f000000⟩,⟨465,0x25fdb34911ca8b7997a6c000000⟩,⟨192,0xed18c60e20c4163b9e50000000⟩,⟨113,0x87d853d835c17695afc0000000⟩,⟨91,0x6b6ef555870e876885cf000000⟩,⟨115,0x8549fdd91227f00a2401000000⟩,⟨93,0x69c99d6105e2f0f93fbb000000⟩,⟨55,0x3dba4298a060b6c2882a000000⟩,⟨55,0x3d1c8870ec30e10007a7000000⟩,⟨55,0x3c7fbaec65fe0e06fb28000000⟩,⟨56,0x3cf92c7039153514573e000000⟩,⟨56,0x3c588b80ed4feb8e198e000000⟩,⟨57,0x3cc874e3554fa3261024000000⟩,⟨73,0x4ce85b70a46da83a0109000000⟩,⟨57,0x3b5303a01d1e32a6eeca000000⟩,⟨74,0x4c12d6323065e0a0631e000000⟩,⟨108,0x6d210ec8c4365256f8fd000000⟩,⟨109,0x6be18b6c7cdf876a521a000000⟩,⟨120,0x742d454c9f08240ed81a000000⟩,⟨147,0x8aaade99e9921e14891a000000⟩,⟨114,0x68cfb2a87a447f41dd0f000000⟩,⟨71,0x4016b515614e3a445a56000000⟩,⟨72,0x4011a38b4753c3be342e000000⟩,⟨117,0x6626913bbe5073dd0d39000000⟩,⟨92,0x4ea303b73bf03f21facb000000⟩,⟨55,0x2e4f25cabb4989e6d24a000000⟩,⟨94,0x4df12ea9eef43f0919a3000000⟩,⟨218,0xaefec918a8f56da8fbbf000000⟩,⟨345,0x104e9a6e1276101c52712000000⟩,⟨476,0x149171a4a77f97871a737000000⟩,⟨729,0x1b707ac16dfe497d15cf2000000⟩,⟨980,0x1de0051de451d01758393000000⟩,⟨48,0x14609622ff78183243cc000000⟩,⟨695,0x109fc0db0e21f9af9980c000000⟩,⟨969,0x120397908bc0ab9709e94000000⟩,⟨499,0x736e53e3662a110148fb000000⟩,⟨625,0x7502c3c03267ed8229d0000000⟩,⟨980,0x8292a14d8b0e4b81f99b000000⟩,⟨287,0x1bc98ded1141d0cf8e1e000000⟩,⟨980,0x42212d9aa1a6100c4f21000000⟩,⟨980,0x1fe6740764e959e13fb5000000⟩,⟨980,0xa75e7ac0ee9e04c1da9000000⟩,⟨288,0xc43c6f0e65b43a34f8000000⟩,⟨519,0x46bbab2b232d10efd6000000⟩]
theorem pwx:psa.sound pww=true :=Kq
theorem prC:pvh psa 1000 ouZ:=pvq pwx Kq
def pwy:List Block:=[⟨195,0x139d0a9332a83a5f0cc0fe80000⟩,⟨310,0x1de19b46e6598f6098ac2200000⟩,⟨568,0x32c37e5703458b3a26835e00000⟩,⟨438,0x23c8a6e54a48012f33f53980000⟩,⟨181,0xdf800ffe94fcc0b3b8b7480000⟩,⟨106,0x7f6d6271d7fabec940b6380000⟩,⟨86,0x6587f48018017445103dc80000⟩,⟨109,0x7e536a12cf1e3cd20e04c00000⟩,⟨87,0x62f4d191165e1d394794f80000⟩,⟨52,0x3a5c2b42778f8e9b1caba80000⟩,⟨51,0x38aba122b350abd1a288d80000⟩,⟨53,0x3a4d0a4b734810f8bdf5c80000⟩,⟨53,0x39b392ad780ca2071e1b200000⟩,⟨52,0x380895cbbe1e4b77fe45980000⟩,⟨54,0x3995ced57c9834655283080000⟩,⟨68,0x47a557ed77a0b4099f5ff80000⟩,⟨54,0x3835c238d35066b1d1c8c00000⟩,⟨70,0x47f7f951cc2b0d0f25f3480000⟩,⟨102,0x6712b9e1d9d6f0588907600000⟩,⟨104,0x66ecd9c2378899ea8929a00000⟩,⟨112,0x6c6c79b1a26869b64088800000⟩,⟨139,0x831f35e2c21ff6cb057b200000⟩,⟨107,0x626099ca011b849cab48980000⟩,⟨68,0x3d60c82a57af922c651c280000⟩,⟨67,0x3b9da0dcd9fae14edabc580000⟩,⟨111,0x60e83deac0c2eefd0b8ec00000⟩,⟨86,0x498105dc811f601db083880000⟩,⟨52,0x2bc87233d0f3fb2415bb380000⟩,⟨88,0x48f82f94e33e948ff990c00000⟩,⟨206,0xa55d24ca09512365941a400000⟩,⟨324,0xf5062b8b46fa95537709480000⟩,⟨447,0x13509892adeb8b84785a0b80000⟩,⟨680,0x1998fd17561d9a581a3c7c00000⟩,⟨949,0x1cc512f9819dbb2b2a972c00000⟩,⟨632,0xf1f5d389c61367c137f0800000⟩,⟨857,0xff20cc540b0a6257c7eec00000⟩,⟨427,0x62cf05b4e159435f1e46680000⟩,⟨517,0x60dcf1f71abbff57f869580000⟩,⟨958,0x789217f85f1525008f2de80000⟩,⟨980,0x379804a69ec62568558a580000⟩,⟨446,0x619df94a9f5aa52c654000000⟩,⟨31,0x64343630a17d3a37e800000⟩]
theorem pwz:psb.sound pwy=true :=Kq
theorem prD:pvh psb 1000 ouZ:=pvq pwz Kq
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Geo.f2k
open scoped Classical
variable[iρ:bpB]
def lHd(x:ℕ):ℚ:=6*(x:ℚ)/(92151602049024*(4000000*(bpB.b:ℚ)))
private theorem pvt{d t k:ℕ}(hb:k≤bpB.tail)
  (hr:d≤t*(bpB.tail-k+1)):lHd d≤pvi (t*(343391-k+1)):=by
 have hB:=bpB.range.2
 unfold bpB.b at hB
 have hh:d*343392≤t*(343391-k+1)*(bpB.tail+1):=by
  apply le_trans (Nat.mul_le_mul_right _ hr)
  rw[Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw[←Nat.sub_add_comm hb, ←Nat.sub_add_comm (show k≤343391 by omega)]
  have he₁:=Nat.sub_add_cancel (show k≤bpB.tail+1 by omega)
  have he₂:=Nat.sub_add_cancel (show k≤343391+1 by omega)
  nlinarith only[congrArg (· * (343392:ℕ)) he₁,
   congrArg (· * (bpB.tail+1)) he₂,Nat.mul_le_mul_left k hB]
 have he:(d:ℚ)*343392≤(↑(t*(343391-k+1):ℕ):ℚ)* bpB.b:=by
  unfold bpB.b
  exact_mod_cast hh
 unfold lHd pvi
 have hP:0<(bpB.b:ℚ):=by unfold bpB.b;positivity
 apply(div_le_div_iff₀ (by positivity) (by norm_num[pvl])).mpr
 unfold pvl
 push_cast at *
 linarith only[he]
variable{N:Net Ω (Fin 5)}{G C s w W M h j n D b₀ u v α β:ℕ}{t:ℚ}
variable{rows:aeP (value M)}{H F:R}{V:System}
variable{ajC:List (ℕ×ℕ)}{p:prb}
local notation "unitC" => baw.avW.factor
/-- Information needed from the raw layer inequality. The clock and the
    two tag directions are fixed across the entire pressure search. -/
structure pra(N:Net Ω (Fin 5)) (h b₀:ℕ) {M:ℕ}
  (rows:aeP (value M)):Prop where
 pos:0<h
 step:0<b₀
 scale:rows.scale=(h*88024:ℕ)
 box:∀i,N.V i≤ba8 slots Ω 88021 28892 baw.avW.baD.hHK
 af6:∀i<rows.n,b₀*(i+1)≤N.T
 rank:∀i<rows.n,rows.R i≤lHd (finrank Ω (N.V (b₀*(i+1))))
theorem pvu(hh:afQ H u v α β)(hn:H≠0)
  (hs:V≤ba8 slots Ω 88021 28892 baw.avW.baD.hHK)
  (hd:∀f∈V,H^n∣f)(hv:V≠ ⊥):
  prb.fits ⟨u,v,α,β⟩ n=true∧lHd (finrank Ω V)≤pvi (prb.agE ⟨u,v,α,β⟩ n):=by
 obtain⟨f,hf,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 obtain⟨hx,hy,hz⟩:=(ba9 slots).mp (bb1 (hd _ hf) hf0 (hs hf))
 obtain⟨hd₁,hd₂,hd₃⟩:=hh.lower hn n
 have hk:n*β≤bpB.tail:=(hd₃ 1).trans (hz 1)
 have hm:=bpB.range.2
 unfold bpB.b at hm
 refine⟨decide_eq_true ⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(show n*β≤343391 by omega)⟩,?_⟩
 let A₀:=fun i=>baw.avW.baD.hHK i-n*(![α,β] i)
 let W:=ba8 slots Ω (88021-n*u) (28892-n*v) A₀
 have hw:Module.Finite Ω W:=(fyC slots Ω _ _ A₀).2
 have le:V≤W.map (LinearMap.mulLeft Ω (H^n)):=by
  intro p hp
  obtain⟨q,rfl⟩:=hd p hp
  have hq:=(shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
  exact⟨q,hJf slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
   (fun i=>Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
 unfold prb.agE
 rw[←Nat.mul_assoc]
 refine pvt hk ?_
 refine(Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
 have ht:=pvs slots Ω (88021-n*u) (28892-n*v) A₀
 rw[Fin.prod_univ_two] at ht
 rw[Nat.mul_assoc]
 exact ht
theorem pra.lKc(m:pra N h b₀ rows)
  (hf:f2l N (value (s+215100)*unitC (h*b₀)) D H)
  (hd:D≤b₀*W)(hh:afQ H p.u p.v p.a p.b):
  pvg rows s W p:=by
 intro i hi hr j hj
 have hd₁:(j:ℚ)*D≤j*(b₀*(W:ℕ):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
 have hd₂:value (s+215100)*unitC (h*b₀)+(j:ℚ)*D<(↑(b₀*(i+1):ℕ):ℚ):=by
  refine(add_le_add le_rfl hd₁).trans_lt ?_
  rw[m.scale] at hj
  have hh':=mul_lt_mul_of_pos_left hj (show 0<(b₀:ℚ) by exact_mod_cast m.step)
  unfold baw.avW.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have hrank:=m.rank i hi
 have hn:N.V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot,lHd,Nat.cast_zero,mul_zero,zero_div] at hrank
  exact hr.not_ge hrank
 obtain⟨he,hb⟩:=pvu hh hf.1 (m.box _) (hf.2 _ (m.af6 i hi) j hd₂) hn
 exact⟨he,hrank.trans hb⟩
theorem pra.j4q(m:pra N h b₀ rows)(ht:j3L rows (aNJ ajC) s)
  (hd:D≤b₀*W)(hf:f2l N (value (s+215100)*unitC (h*b₀)) D H)
  (hW:1000*W≤w*h)(hp:pvh p w ajC):¬ afQ H p.u p.v p.a p.b:=
 fun hh=>hp.nl8 m.pos m.scale ht hW (m.lKc hf hd hh)
theorem pra.pvr{d:ℕ}(m:pra N h b₀ rows)
  (pr:f2m N (h*b₀))(hs:value (s+215100)*88024<(d:ℚ))
  (hf:f2l N (value (s+215100)*unitC (h*b₀)) (h*b₀) H)
  (hy:wt (fsP slots) H=1)(hh:afQ H p.u p.v p.a p.b):
  pvf d rows s h p:=by
 intro i hi hr j hj
 rw[m.scale] at hj
 have hstep:0<(b₀:ℚ):=by exact_mod_cast m.step
 have hd:value (s+215100)*unitC (h*b₀)+(j:ℚ)*(h*b₀:ℕ)<(↑(b₀*(i+1):ℕ):ℚ):=by
  have hh':=mul_lt_mul_of_pos_left hj hstep
  unfold baw.avW.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have hl:prb.j95 d (j+1)≤j:=by
  unfold prb.j95
  split<;>omega
 have hg:0<prb.j95 d (j+1)→value (s+215100)*unitC (h*b₀)<(j:ℚ)*(h*b₀:ℕ):=by
  intro hj'
  have he:(d:ℚ)≤(j:ℚ):=by
   exact_mod_cast (show d≤j by unfold prb.j95 at hj';split at hj'<;>omega)
  have hC:0<((h*b₀:ℕ):ℚ):=by
   have:=m.pos
   have:=m.step
   positivity
  have hu:=mul_lt_mul_of_pos_right (hs.trans_le he) hC
  unfold baw.avW.factor
  push_cast at hu ⊢
  linarith only[hu]
 obtain⟨W,hw,hdW,hx,hy',hz⟩:=pr.av2 hf hy hl hg (m.af6 i hi) hd
 let q:prb:=⟨(j+1)*p.u+prb.j95 d (j+1),(j+1)*p.v+prb.j95 d (j+1),
  (j+1)*p.a,(j+1)*p.b⟩
 have hh':afQ W q.u q.v q.a q.b:=by
  refine⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.1) _).trans hx,
   (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.2.1) _).trans hy',?_,?_⟩
  · exact(Nat.mul_le_mul_left _ hh.2.2.1).trans (hz 0)
  exact(Nat.mul_le_mul_left _ hh.2.2.2).trans (hz 1)
 have hrank:=m.rank i hi
 have hn:N.V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot,lHd,Nat.cast_zero,mul_zero,zero_div] at hrank
  exact hr.not_ge hrank
 obtain⟨he,hb⟩:=pvu (n:=1) hh' hw (m.box _)
  (fun f h=>by rw[pow_one];exact hdW f h) hn
 constructor
 · simpa only[prb.fits,prb.pvn,q,one_mul] using he
 exact hrank.trans (by simpa only[prb.agE,prb.pvo,q,one_mul,Nat.sub_sub] using hb)
theorem pra.ouW{d:ℕ}(m:pra N h b₀ rows)(pr:f2m N (h*b₀))
  (hs:value (s+215100)*88024<(d:ℚ))(ht:j3L rows (aNJ ajC) s)
  (hf:f2l N (value (s+215100)*unitC (h*b₀)) (h*b₀) H)
  (hp:psl d p 1000 ajC)
  (cut:¬ afQ H prW.u prW.v prW.a prW.b)
  (hu:prW.u≤p.u)(hv:1≤p.v):¬ afQ H p.u p.v p.a p.b:=by
 intro hh
 have hy:wt (fsP slots) H=1:=by
  simp only[prW] at cut hu
  unfold afQ at hh cut
  omega
 exact hp.nl8 m.pos m.scale ht le_rfl (m.pvr (p:=p) pr hs hf hy hh)
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
def prd:prb:=⟨4,1,0,1⟩
def psm:List (ℕ×ℕ):=[(1024,5201012),(991,5197158),(940,5175589)]
def puG:List Block:=[⟨271,0x1b4226d8d35635a0c11fc200000⟩,⟨433,0x29bc8883031e7ce1fd567600000⟩,⟨980,0x5694f02fcef01e283a39c600000⟩,⟨980,0x4c5d7a5046e0fc32125c9900000⟩,⟨980,0x42fdbb322ea6fea39e473800000⟩,⟨980,0x3a6bcec8f50134cc9cfc1300000⟩,⟨980,0x2d833c30543cb2ae95092500000⟩,⟨980,0x160ff0b866462ff2603a9a00000⟩,⟨980,0xfc8e65414ab59cd86d82e00000⟩,⟨980,0xad1cacb951a38d5e259a200000⟩,⟨980,0x70304d934ff0cb4619df600000⟩,⟨980,0x43569783446fbf610c42a00000⟩,⟨980,0x2423be4c560140c192b3e00000⟩,⟨980,0x1032d9c0d39494bc1723200000⟩,⟨980,0x525e5c234276ee6d780600000⟩,⟨980,0xa5c24116c5f119e5bba00000⟩,⟨23,0x755f06237f2788000000⟩]
theorem puM:prd.ouY 5368 puG=true :=Kq
theorem pss:psl 5368 prd 1000 psm:=
 puS puM Kq
def psn:List (ℕ×ℕ):=[(851,5090917)]
def puH:List Block:=[⟨980,0x5e7685570e3704a635fb9600000⟩,⟨519,0x2d93e177fafe9a4a8e21b100000⟩,⟨980,0x4e3a64d00e9e32bee1a31f00000⟩,⟨980,0x44b2af9a1acf8d741ac17e00000⟩,⟨980,0x3bfaa93d694b28e7ccc2d900000⟩,⟨980,0x3408813e13d8ab199f482000000⟩,⟨980,0x18cfbb1c74a36d26b9ab3e00000⟩,⟨980,0x10dd56b65a4406e6b79df600000⟩,⟨980,0xba9dc40e011245088206a00000⟩,⟨980,0x7a6289b8b54247d52acfe00000⟩,⟨980,0x4aafbf16e32d35ebfd2b200000⟩,⟨980,0x29184ae8d53e3ca95608600000⟩,⟨980,0x1335f7fdfdeef7ab6657a00000⟩,⟨980,0x6a97534f7c770d23308e00000⟩,⟨980,0x11a557b855e203f950c200000⟩,⟨208,0x14bb55fb57f2538b1000000⟩]
theorem puN:prd.ouY 5484 puH=true :=Kq
theorem pst:psl 5484 prd 1000 psn:=
 puS puN Kq
def pso:List (ℕ×ℕ):=[(786,4989589),(760,4939332),(745,4907744),(733,4881088),(718,4846020)]
def puI:List Block:=[⟨980,0x5e7685570e3704a635fb9600000⟩,⟨980,0x539df0f3053287aa869fa900000⟩,⟨155,0xc4a27060a9165cca5344d00000⟩,⟨257,0x13d61956611453034050a400000⟩,⟨151,0xb58694305ba868e72b69700000⟩,⟨122,0x90073011c5682c499099e00000⟩,⟨154,0xb27c558cda0dae3026f8900000⟩,⟨980,0x41c38145df8dc3312df3ce00000⟩,⟨980,0x394d2a32757e617273786900000⟩,⟨980,0x303a2ef90d761101199e5c00000⟩,⟨980,0x151d23e6ac7e96f139c6e200000⟩,⟨980,0xf06be66a93180242f683600000⟩,⟨980,0xa3accc032e3265e61b4aa00000⟩,⟨980,0x691c4ddb867bf4b6ffb3e00000⟩,⟨980,0x3e48aea9b14677b16caf200000⟩,⟨980,0x20c71532ebf22612ff2c600000⟩,⟨980,0xe338c4b9beda55b281ba00000⟩,⟨980,0x43102d74eb6094b2c6ce00000⟩,⟨868,0x691c0eb6aa81a42365200000⟩]
theorem puO:prd.ouY 5676 puI=true :=Kq
theorem psu:psl 5676 prd 1000 pso:=
 puS puO Kq
def psp:List (ℕ×ℕ):=[(706,4816550),(699,4798774),(692,4780563),(685,4761915),(678,4742827),(671,4723297),(664,4703322),(655,4676982),(648,4655980),(639,4628310),(626,4587007),(613,4544106),(599,4496100)]
def puJ:List Block:=[⟨980,0x5e7685570e3704a635fb9600000⟩,⟨980,0x539df0f3053287aa869fa900000⟩,⟨964,0x4883cf3b5da465fb91e0da00000⟩,⟨73,0x51ee58ec631341cf8ee3800000⟩,⟨74,0x523aba77a50319dba62af00000⟩,⟨75,0x527ff494100dfc1281a0b00000⟩,⟨75,0x51a8c5439f920d435046200000⟩,⟨76,0x51e5793b699e27d657f1100000⟩,⟨76,0x510b889bfd32527d5ab3800000⟩,⟨98,0x674228b380462f4cced5c00000⟩,⟨78,0x51306a0f863ed32c30e7a00000⟩,⟨100,0x66ced68c91e83796899e600000⟩,⟨147,0x948aa816abe734c8fdbc400000⟩,⟨149,0x9375c99fb5b16de2c94ad00000⟩,⟨162,0x9cd50d4523012d33795ce00000⟩,⟨980,0x36a411edf9d3efcd284f9b00000⟩,⟨980,0x2b1c1e99740d031c75c72a80000⟩,⟨980,0x12ec4d2ef3b219fdea3fca00000⟩,⟨980,0xd48ef2c1d0ca55b898b5e00000⟩,⟨980,0x8e2bcefa470deba53181200000⟩,⟨980,0x592514ab0437b34bab4e600000⟩,⟨980,0x330b54f596a16c95170da00000⟩,⟨980,0x1976050ab4b345ac59aee00000⟩,⟨980,0xa037e2a3ce3dafe2c22200000⟩,⟨980,0x258fda335b837391b57600000⟩,⟨540,0x17f61171f5da153a27a00000⟩]
theorem puP:prd.ouY 5881 puJ=true :=Kq
theorem psv:psl 5881 prd 1000 psp:=
 puS puP Kq
def psq:List (ℕ×ℕ):=[(582,4435251),(569,4386803),(561,4356153),(553,4324860),(540,4272623),(530,4231262),(524,4205947),(514,4162920),(491,4059932),(456,3892172),(410,3650688)]
def puK:List Block:=[⟨980,0x5e7685570e3704a635fb9600000⟩,⟨980,0x539df0f3053287aa869fa900000⟩,⟨980,0x49a43d2432549945c0028800000⟩,⟨980,0x407f748aab0d83952786a300000⟩,⟨387,0x17209c437d7a5a1648666800000⟩,⟨157,0x905a5fda1d9175f6eaaac00000⟩,⟨97,0x578e972eea903c5438c9a00000⟩,⟨98,0x5735ce5f209452f21ce4e00000⟩,⟨162,0x8d711531bac4b7ee0b98f00000⟩,⟨126,0x6bb1cd488fe653f531b0d00000⟩,⟨76,0x3ffd988993840003cb12200000⟩,⟨129,0x6af760e2d6f384337625000000⟩,⟨303,0xf3384d8d74e0220956a3600000⟩,⟨478,0x1697dd6c3bb1d6fd5cbb4c00000⟩,⟨370,0x105e084cc0c5d2b8f2714e00000⟩,⟨980,0x11719820d1072ad4edca1600000⟩,⟨980,0xc1e3b338019fb5a76498a00000⟩,⟨980,0x7fe834b36bae2eb8d0b1e00000⟩,⟨980,0x4eb25c622817bb0d49dd200000⟩,⟨980,0x2bd4643638646b70cd0a600000⟩,⟨980,0x14e76a30c62abef12b29a00000⟩,⟨980,0x78b7062230fa2de092ae00000⟩,⟨980,0x1675ce9c8c672c8dffe200000⟩,⟨304,0x41b9b07fd20b1a95b000000⟩]
theorem puQ:prd.ouY 6303 puK=true :=Kq
theorem psw:psl 6303 prd 1000 psq:=
 puS puQ Kq
def psr:List (ℕ×ℕ):=[(345,3265761)]
def puL:List Block:=[⟨980,0x5e7685570e3704a635fb9600000⟩,⟨980,0x539df0f3053287aa869fa900000⟩,⟨980,0x49a43d2432549945c0028800000⟩,⟨980,0x407f748aab0d83952786a300000⟩,⟨980,0x3825b9e4b9d9c337e8f46a00000⟩,⟨980,0x308d480ede42074f167a4d00000⟩,⟨560,0x189c7c93a25c66b216af4e00000⟩,⟨980,0x109f07178d036fd0b8f6de00000⟩,⟨980,0xb790cf9d1264b7e0d4cd200000⟩,⟨980,0x78133182ea6c6642a79a600000⟩,⟨980,0x4903e3a8e9cbc62939c5a00000⟩,⟨980,0x27f6169cca0f03ce913ee00000⟩,⟨980,0x1283defb6cd0b9ae87f6200000⟩,⟨980,0x64e3570dbb9f086cbdb600000⟩,⟨980,0xfcf6b848821f56dedea00000⟩,⟨167,0xaaad2411834d2bdf000000⟩]
theorem puR:prd.ouY 6440 puL=true :=Kq
theorem psx:psl 6440 prd 1000 psr:=
 puS puR Kq
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e
open ahk.Geo baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
def nGZ(d:ℕ)(ajC:List (ℕ×ℕ))(s k f:ℕ):Bool:=
 decide ((s+215100)*88024<d*100000000) && decide ((k,f)∈ajC)
def prc(s k f:ℕ):Bool:=
 nGZ 5368 psm s k f ||
 nGZ 5484 psn s k f ||
 nGZ 5676 pso s k f ||
 nGZ 5881 psp s k f ||
 nGZ 6303 psq s k f ||
 nGZ 6440 psr s k f
theorem prc.use{M s:ℕ}{tab:aeP (value M)}
  (h:j3L tab (fun k f=>prc s k f=true) s):
  ∃(d:ℕ) (ajC:List (ℕ×ℕ)),value (s+215100)*88024<(d:ℚ) ∧
   j3L tab (aNJ ajC) s∧psl d prd 1000 ajC:=by
 obtain⟨k,f,h₀,h₁⟩:=h
 have go (d:ℕ) (fs:List (ℕ×ℕ)) (h:nGZ d fs s k f=true)
   (cert:psl d prd 1000 fs):
   ∃(d:ℕ) (ajC:List (ℕ×ℕ)),value (s+215100)*88024<(d:ℚ) ∧
    j3L tab (aNJ ajC) s∧psl d prd 1000 ajC:=by
  simp only[nGZ,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨d,fs,?_,⟨k,f,h.2,h₁⟩,cert⟩
  change (↑(s+215100:ℕ):ℚ)/100000000*88024<d
  rw[div_mul_eq_mul_div,div_lt_iff₀ (by norm_num)]
  exact_mod_cast h.1
 simp only[prc,Bool.or_eq_true] at h₀
 rcases h₀ with (((((h | h) | h) | h) | h) | h)
 · exact go _ _ h pss
 · exact go _ _ h pst
 · exact go _ _ h psu
 · exact go _ _ h psv
 · exact go _ _ h psw
 · exact go _ _ h psx
namespace n5E
def prL:Bin→ List Bin→Bool
 | _,[]=>true
 | i,j::l=>(decide (i.gap=j.gap) || prc j.gap i.k i.fee) && prL j l
variable{A:Check}{M:ℕ}{L:aeP (value M)}{r t:Bin}{l:List Bin}{p b:ℕ→ℕ}
theorem Path.psk{B:Check}{A:Bin→ℕ→ Prop}{ajC:ℕ→ℕ→ Prop}
  (h:Path B M r l)
  (test:∀i∈r::l,A i i.hi→ gaW B L i)
  (hEN:∀i∈r::l,0< i.k→ajC i.k i.fee)
  (co:prL r l=true)(init:A r r.lo)(hi:j3L L (fun k f=>ajC k f∧prc r.gap k f=true) r.gap):
  ∃i∈r::l, ∃j∈r::l,i.check=true∧j.check=true ∧
   i.gap≤j.gap∧i.stop≤j.stop∧(i=j∨i.hi=j.lo)∧A i i.lo∧j3L L (fun k f=>ajC k f∧prc j.gap k f=true) j.gap∧ ¬A j i.hi:=by
 induction h with
 | last i p b h=>
  have hc:=h
  simp only[n5G,Bool.and_eq_true] at hc
  exact⟨i,by simp,i,by simp,hc.1.1,hc.1.1,le_rfl,le_rfl,Or.inl rfl,init,hi,
   fun q=>aPM h (test i (by simp) q)⟩
 | step i j l p b h tail ih=>
  rw[prL,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at co
  have h':=h
  simp only[ae5,Bool.and_eq_true,decide_eq_true_eq] at h'
  by_cases ha:A i i.hi
  · have pay:j3L L (fun k f=>ajC k f∧prc j.gap k f=true) j.gap:=by
     rcases advance h (test i (by simp) ha) with he|⟨hk,_,hz⟩
     · rwa[←he]
     rcases co.1 with eq|ok
     · rwa[←eq]
     exact⟨_,_,⟨hEN i (by simp) hk,ok⟩,hz⟩
    by_cases hb:A j i.hi
    · rw[h'.2.1] at hb
      obtain⟨a,ha,b,hb',hh⟩:=ih (fun a h=>test a (List.mem_cons_of_mem _ h))
       (fun a h=>hEN a (List.mem_cons_of_mem _ h)) co.2 hb pay
      exact⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb',hh⟩
    have hc:=tail.valid j (by simp)
    exact⟨i,by simp,j,by simp,h'.1.1,hc,h'.2.2.1,h'.2.2.2.1,Or.inr h'.2.1,init,pay,hb⟩
  exact⟨i,by simp,i,by simp,h'.1.1,h'.1.1,le_rfl,le_rfl,Or.inl rfl,init,hi,ha⟩
end n5E
end ahk.Certificate.a9e
end
end
section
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
namespace dQE.kRE
open baw.Lift.d3g
open scoped Classical
structure Bracket where
 b:ℕ
 delta:ℕ
 e:ℕ
def kRL:Bracket:=⟨343392,0,14018⟩
def kRM:Bracket:=⟨319872,24,14235⟩
def kRS:Bracket:=⟨275520,80,15045⟩
def Bracket.cost(p:Bracket)(h:ℕ):=3*h-p.delta
def Bracket.aaK(p:Bracket)(i:ℤ):ℤ:=
 100000000*aaL nf3 4783 4000000 p.b i -
 11168834*(4000000*(p.b:ℤ)*92151602049024)*(3*i-p.delta)*88024*6
def Bracket.bgn(p:Bracket):=
 0<p.b∧p.delta≤150∧0≤p.aaK 1097∧0≤p.aaK 1144
theorem kRR:kRL.bgn∧kRM.bgn∧kRS.bgn:=by
 unfold Bracket.bgn
 decide+kernel
theorem Bracket.affine(p:Bracket)(l t i:ℤ):
  (t-l)*p.aaK i=(t-i)*p.aaK l+(i-l)*p.aaK t:=by
 unfold aaK aaL cfs.dQK
 ring
theorem Bracket.nmm{p:Bracket}(ok:p.bgn)(hl:1097≤h)(hu:h≤1144):
  (11168834:ℤ)*(4000000*(p.b:ℤ)*92151602049024)*(p.cost h)*88024*6 ≤
   100000000*principal 64468 88021 28892 4783 3999999 (p.b-1) h:=by
 obtain⟨hb,hd,he,hf⟩:=ok
 have hg:0≤p.aaK h:=by
  apply nonneg_of_mul_nonneg_right _ (by decide:(0:ℤ)<1144-1097)
  rw[Bracket.affine]
  exact add_nonneg (mul_nonneg (by omega) he) (mul_nonneg (by omega) hf)
 have e:=dQ0 nf4 4783 4000000 p.b h (by decide)
  hb (kRP hl hu).stop
 apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num:(0:ℤ)≤100000000))
 unfold Bracket.aaK at hg
 unfold Bracket.cost
 rw[Nat.cast_sub (by omega),Nat.cast_mul]
 norm_num only[Nat.cast_ofNat]
 exact sub_nonneg.mp hg
def Bracket.aeQ(p:Bracket)(h v:ℕ):=
 h+2*v≤p.cost h∧1000*aav h v≤p.e*p.cost h
theorem npa{v:ℕ}(hl:1097≤h)(hu:h≤1144)(hv:v≤h):
  kRL.aeQ h v∨kRM.aeQ h v∨kRS.aeQ h v:=by
 unfold Bracket.aeQ Bracket.cost kRL kRM kRS aav
 dsimp only
 omega
def Bracket.aCO(p:Bracket)(g:a5j)(w:K)(t:Finset K)(h v:ℕ):=
 p.bgn∧p.aeQ h v ∧
 (∃nh U,dZU 88021 28892 (altitude 64468 88021 28892 nh)
    3999999 (p.b-1) g w t (2*nh-h) (aav h v) (p.cost h) (p.cost h)
    (principal 64468 88021 28892 4783 3999999 (p.b-1) h) U)
theorem npb(c:Chord r g t B V F a w)
  (hm:∀z∈t,178276≤(marks r (g z)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144):
  let k:=B.natDegree+a
  let v:=d3i B
  v≤k∧(kRL.aCO g w t k v∨kRM.aCO g w t k v∨kRS.aCO g w t k v):=by
 intro k v
 have hk:1097≤k:=by unfold k;omega
 have hu':k≤1144:=hu
 obtain⟨hv,lift⟩:=d3j c hl hu
 change v≤k at hv
 have prove (p:Bracket) (ok:p.bgn) (rate:p.aeQ k v):p.aCO g w t k v:=by
  have hd:=ok.2.1
  have hc:2*k≤p.cost k:=by unfold Bracket.cost;omega
  have hp:dQC g w t k (aav k v) (p.cost k):=by
   exact lift _ _ (by omega) rate.1 (by unfold aav Bracket.cost;omega) (by unfold aav;omega)
  exact⟨ok,rate,dZQ _ _ hm hp (kRP hk hu') hc⟩
 refine⟨hv,?_⟩
 obtain⟨ha,hb,hc⟩:=kRR
 rcases npa hk hu' hv with h|h|h
 · exact .inl (prove _ ha h)
 · exact .inr (.inl (prove _ hb h))
 · exact .inr (.inr (prove _ hc h))
end dQE.kRE
end baw.avW.Mixed
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW.Mixed.dQE.kRE
set_option backward.isDefEq.respectTransparency false
variable[iρ:bpB]
open baw.baA abk.Geometry dZX.dZY dRo.dRr
open dRp.dRn
open abk.a5m abk.a5m.Orbit K1 a6C Module Finset
variable{h i H:ℕ}{U:Submodule L dZ1}
def ptU:ℕ:=4000000*bpB.b*92151602049024
theorem pwP:0<(ptU:ℚ):=by
 have hb:0<bpB.b:=Nat.succ_pos _
 unfold ptU
 positivity
def ptV(H:ℕ)(U:Submodule L dZ1)(h i:ℕ):ℚ:=
 6*(Mixed.drop 88021 28892 H 3999999 bpB.tail U h i:ℚ)/ptU
theorem pwQ(hi:i<H):
  6*Mixed.drop 88021 28892 H 3999999 bpB.tail U h i≤ptU:=by
 let W:=H-(i+1)
 let T:=Amb 88021 28892 3999999 bpB.tail (131071+h)
 have le:Mixed.axa 88021 28892 H 3999999 bpB.tail U h i≤T (W+1):=by
  rw[show W+1=H-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=kgr (E:=L) (M:=dZ1)
  (Mixed.axa 88021 28892 H 3999999 bpB.tail U h i) (T W)
 have li:=aBO (fun a=>le (hf a)) ht
 have eq:Mixed.axa 88021 28892 H 3999999 bpB.tail U h i⊓T W =
   Mixed.axa 88021 28892 H 3999999 bpB.tail U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (Mixed.kd6 (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show Mixed.drop 88021 28892 H 3999999 bpB.tail U h i=n by unfold Mixed.drop;omega]
 have he:fup 88021 28892 28892 (28892/2)=15356474362984:=by
  exact_mod_cast baw.avW.count
 rw[he] at li
 unfold ptU bpB.b
 omega
variable{p:Bracket}{g:a5j}{t:Finset K}{w:K}{τ:ℕ}
namespace Bracket
def ptS(p:Bracket)(h:ℕ):=altitude 64468 88021 28892 h
def ptK(p:Bracket)(g:a5j)(w:K)(t:Finset K)(h τ nh:ℕ)(U:Submodule L dZ1):=
 dZU 88021 28892 (p.ptS nh) 3999999 bpB.tail g w t (2*nh-h) τ (p.cost h) (p.cost h)
  (principal 64468 88021 28892 4783 3999999 bpB.tail h) U
variable{nh:ℕ}
theorem pqz(ok:p.bgn)(lo:1097≤h)(hi:h≤1144)(link:p.b=bpB.b)
  (u:p.ptK g w t h τ nh U):
  11168834*ptU*(p.cost h*88024) ≤
  100000000*6*finrank L (Mixed.axa 88021 28892 (p.ptS nh) 3999999 bpB.tail U (2*nh-h) 0):=by
 have he:=nmm ok lo hi
 unfold ptU
 rw[link] at he
 unfold bpB.b at he ⊢
 simp only[Nat.add_sub_cancel] at he
 push_cast at he
 apply Int.ofNat_le.mp
 push_cast
 have hh:=u.rank
 unfold ptS at hh ⊢
 linarith only[he,hh]
def ptY(ok:p.bgn)(lo:1097≤h)(hi:h≤1144)(link:p.b=bpB.b)
  (u:p.ptK g w t h τ nh U):ahk.aeP (11168834/100000000:ℚ) where
 n:=p.ptS nh
 scale:=(p.cost h*88024:ℕ)
 R:=ptV (p.ptS nh) U (2*nh-h)
 pos:=by
  exact_mod_cast (show 0<p.cost h*88024 by have:=u.lo;omega)
 lower:=fun i _=>by unfold ptV;positivity
 upper:=by
  intro i hi
  have hd:0<(ptU:ℚ):=pwP
  apply(div_le_iff₀ hd).mpr
  rw[one_mul]
  exact_mod_cast pwQ (U:=U) (h:=2*nh-h) hi
 total:=by
  have hd:0<(ptU:ℚ):=pwP
  unfold ptV
  rw[←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum,Mixed.kdt]
  apply(le_div_iff₀ hd).mpr
  have hq:=(Nat.cast_le (α:=ℚ)).mpr (pqz ok lo hi link u)
  push_cast at hq ⊢
  linarith only[hq]
end Bracket
end baw.avW.Mixed.dQE.kRE
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW.Mixed.dQE.kRE
section
set_option backward.isDefEq.respectTransparency false
variable[iρ:bpB]
open baw.baA abk.Geometry MvPolynomial
open dRo.dTh (dVZ bb9)
open dZX.dZY (dZ1)
open a6C (L)
open K1 (K)
open ahk.Geo (kfg slots point Ω fAI fza System R Generic)
open abk.a5m abk.a5m.Orbit
open scoped Classical
variable{h i m nh:ℕ}{U:Submodule L dZ1}{p:Bracket}
variable{g:a5j}{t:Finset K}{w z:K}
open Module
section
def ptT:Fin 2→ℕ:= ![3999999,bpB.tail]
def ptW(p:Bracket)(h:ℕ):=f2t (p.cost h*p.e) (p.cost h*1000)
structure ptJ(p:Bracket) (h m nh:ℕ):Prop where
 ok:p.bgn
 place:1097≤h∧h≤1144
 cover:p.aeQ h m
 link:p.b=bpB.b
 slopeLow:1000≤p.e
 cap:p.ptS nh≤6*K1.p
namespace ptJ
theorem lzr(s:ptJ p h m nh)(j:Fin 5):
  1000*khz (aav h m) (p.cost h) (p.cost h) j≤ptW p h j:=by
 have hc:=s.cover.2
 rw[mul_comm p.e] at hc
 fin_cases j<;>simp[ptW,khz,f2t,aav]<;>first | exact hc | exact(mul_comm _ _).le
theorem le(s:ptJ p h m nh)(j:Fin 5):p.cost h*1000≤ptW p h j:=by
 have hf:=s.slopeLow
 fin_cases j<;>simp[ptW,f2t]<;>exact Nat.mul_le_mul_left _ hf
theorem low(s:ptJ p h m nh):6≤p.cost h:=by
 have:=s.place.1
 have hh:=s.ok.2.1
 unfold Bracket.cost
 omega
theorem positive(s:ptJ p h m nh)(j:Fin 5):0<ptW p h j:=by
 have:=s.low
 exact lt_of_lt_of_le (by omega) (s.le j)
def net(s:ptJ p h m nh)(g:a5j)(w:K)(t:Finset K):Net Ω (Fin 5):=
 filtration slots ptT (f2w g w t) (1000*p.ptS nh) s.positive
theorem valid(s:ptJ p h m nh):(s.net g w t).Valid bb9:=by
 intro j
 have hq:p.ptS nh≤bb9*p.cost h:=by
  have:=s.cap
  rw[mul_comm 6] at this
  exact this.trans (Nat.mul_le_mul_left K1.p s.low)
 refine le_trans ?_ (Nat.mul_le_mul_left bb9 (s.le j))
 change 1000*p.ptS nh≤_
 rw[mul_comm 1000,mul_assoc bb9 _ 1000 |>.symm]
 exact Nat.mul_le_mul_right 1000 hq
theorem sample(s:ptJ p h m nh)(hz:z∈t):
  (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z)))=0:=
 pt1 slots ptT (f2w g w t) ⟨z,hz,rfl⟩ (1000*p.ptS nh) s.positive
theorem ptX(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)
  (hi:i<p.ptS nh):
  Mixed.drop 88021 28892 (p.ptS nh) 3999999 bpB.tail U (2*nh-h) i ≤
   finrank Ω ((r.net g w t).V (1000*(i+1))):=by
 obtain⟨f,hf,li⟩:=Mixed.kch (U:=U) (D₀:=88021) (W₀:=28892)
  (A₀:=3999999) (B₀:=bpB.tail) (h:=2*nh-h) hi
 refine pt2 slots ptT (f2w g w t) MonomialOrder.lex _ (entry ∘ f)
  (kc4 li) (fun j=>Mixed.kc3 (hf j)) ?_
 rintro j _ ⟨z,hz,rfl⟩
 exact⟨kfg g w z,rfl,(dZU.kea s hi (hf j) hz).raise 1000 r.lzr⟩
end ptJ
end
section
namespace ptJ
abbrev full(r:ptJ p h m nh) (g:a5j) (w:K) (t:Finset K) (i:ℕ):=
 sections slots ptT (f2w g w t) (ptW p h) (1000*(i+1))
theorem kEJ(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(hi:i<p.ptS nh):
  ptV (p.ptS nh) U (2*nh-h) i≤6*(finrank Ω (full r g w t i):ℚ) /
   (92151602049024 * ∏j,((ptT j:ℚ)+1)):=by
 have hx:(92151602049024 * ∏j,((ptT j:ℚ)+1))=(ptU:ℚ):=by
  norm_num[ptT,Fin.prod_univ_two,ptU,bpB.b]<;>ring
 rw[hx,ptV]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.ptX s hi)) (by norm_num)
theorem five(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(hi:i<p.ptS nh)
  (hr:0<ptV (p.ptS nh) U (2*nh-h) i):
  ∃d,fyv slots ptT (full r g w t i) 5 (ptV (p.ptS nh) U (2*nh-h) i) d:=by
 have hv:=r.kEJ s hi
 refine fyJ MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) ?_ hv
 intro hz
 rw[hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
 exact not_lt_of_ge hv hr
theorem three(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(hi:i<p.ptS nh)
  (hr:0<ptV (p.ptS nh) U (2*nh-h) i):
  ∃d,fyv fzd (adu fy2 ptT)
   (fyZ (Generic 2) (dIt slots Ω) (full r g w t i)) 3 (ptV (p.ptS nh) U (2*nh-h) i) d:=
 fyw.data MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) hr (r.kEJ s hi)
theorem ptQ(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(hi:i<p.ptS nh)
  (hr:0<ptV (p.ptS nh) U (2*nh-h) i):
  ∃d,fyv fyS (adu fy3 ptT)
   (fyZ (Generic 1) (dIt fza Ω) (full r g w t i)) 4 (ptV (p.ptS nh) U (2*nh-h) i) d:=
 fyx.data MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) hr (r.kEJ s hi)
theorem ptR(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(hi:i<p.ptS nh)
  (hr:0<ptV (p.ptS nh) U (2*nh-h) i):
  ∃d,fyv fyS (adu fAD ptT)
   (fyZ (Generic 1) (dIt fAI Ω) (full r g w t i)) 4 (ptV (p.ptS nh) U (2*nh-h) i) d:=
 fAC.data MonomialOrder.lex (by simp) (nl1 _ _ _ _ _) hr (r.kEJ s hi)
end ptJ
end
section
namespace ptJ
variable{μ:ℚ}{rows:ahk.aeP μ}
structure ptI(p:Bracket) (U:Submodule L dZ1) (h nh:ℕ) {μ:ℚ} (rows:ahk.aeP μ):Prop where
 num:rows.n=p.ptS nh
 weight:rows.scale=(p.cost h*88024:ℕ)
 rank:rows.R=ptV (p.ptS nh) U (2*nh-h)
def ptZ(r:ptJ p h m nh)(u:p.ptK g w t h (aav h m) nh U):=
 Bracket.ptY r.ok r.place.1 r.place.2 r.link u
theorem pattern(r:ptJ p h m nh)(u:p.ptK g w t h (aav h m) nh U):
  ptI p U h nh (r.ptZ u):=⟨rfl,rfl,rfl⟩
theorem ptP(r:ptJ p h m nh):0<factor (p.cost h*1000):=by
 have hh:0<p.cost h:=by have:=r.low;omega
 unfold factor;positivity
theorem level(r:ptJ p h m nh)(link:ptI p U h nh rows)(i:ℕ):
  ((1000*(i+1):ℕ):ℚ)/factor (p.cost h*1000)=rows.level i:=by
 rw[ahk.aeP.level,link.weight,factor]
 have hh:0<p.cost h:=by have:=r.low;omega
 push_cast
 field_simp
<;>ring
theorem box(r:ptJ p h m nh) (g w t j):
  (r.net g w t).V j≤ba8 slots Ω 88021 28892 ptT:=nl1 _ _ _ _ _
variable{τ κ F:Type} [Fintype τ][Fintype κ][Field F][Algebra Ω F]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{lim:κ→ℕ}{n:ℕ}
variable{π:R →ₐ[Ω] MvPolynomial τ F}
theorem focus(r:ptJ p h m nh)(link:ptI p U h nh rows)
  (hc:∀j,fyZ F π ((r.net g w t).V j)≤ba8 E F 88021 28892 lim)
  (hd:∀i<p.ptS nh,0<ptV (p.ptS nh) U (2*nh-h) i →
   ∃d,fyv E lim (fyZ F π (full r g w t i)) n (ptV (p.ptS nh) U (2*nh-h) i) d):
  Focus (r.net g w t) π E lim (factor (p.cost h*1000)) n rows:=by
 refine⟨⟨r.ptP,fun j _=>fyB E (hc j) (by decide) (by decide) (fun _=>le_rfl)⟩,?_⟩
 intro i hi hr
 rw[link.num] at hi
 rw[link.rank] at hr ⊢
 obtain⟨d,hd'⟩:=hd _ hi hr
 exact⟨1000*(i+1),d,Nat.mul_le_mul_left 1000 hi,r.level link i,hd'⟩
theorem ptN(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(link:ptI p U h nh rows):
  Focus (r.net g w t) (dIt fza Ω) fyS (adu fy3 ptT) (factor (p.cost h*1000)) 4 rows:=
 r.focus link (fun j=>fyx.fto (r.box g w t j)) (fun _ hi=>r.ptQ s hi)
theorem ptO(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(link:ptI p U h nh rows):
  Focus (r.net g w t) (dIt fAI Ω) fyS (adu fAD ptT) (factor (p.cost h*1000)) 4 rows:=
 r.focus link (fun j=>fAC.fto (r.box g w t j)) (fun _ hi=>r.ptR s hi)
theorem ptM(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(link:ptI p U h nh rows):
  Focus (r.net g w t) (dIt slots Ω) fzd (adu fy2 ptT) (factor (p.cost h*1000)) 3 rows:=
 r.focus link (fun j=>fyw.fto (r.box g w t j)) (fun _ hi=>r.three s hi)
theorem ptL(r:ptJ p h m nh)(s:p.ptK g w t h (aav h m) nh U)(link:ptI p U h nh rows):
  Focus (r.net g w t) (AlgHom.id Ω R) slots ptT (factor (p.cost h*1000)) 5 rows:=
 r.focus link (fun j=>by rw[pt0];exact r.box g w t j) (fun _ hi=>by rw[pt0];exact r.five s hi)
end ptJ
end
end
section
set_option backward.isDefEq.respectTransparency false
variable[iρ:bpB]
open baw.baA abk.Geometry
open dZX.dZY (dZ1)
open a6C (L)
open K1 (K)
open ahk ahk.Geo ahk.Certificate.a9e
open abk.a5m abk.a5m.Orbit
open scoped Classical
variable{h i m nh:ℕ}{U:Submodule L dZ1}{p:Bracket}
variable{g:a5j}{t:Finset K}{w z:K}
open Module
namespace ptJ
theorem m2I(r:ptJ p h m nh) (g w t):bbV (r.net g w t) (p.cost h*p.e) (p.cost h*1000):=by
 refine⟨r.valid,?_,r.le,?_,rfl,rfl⟩
 · intro i
   change ptW p h i≤_
   have hf:=r.slopeLow
   fin_cases i<;>simp[ptW,f2t]<;>exact Nat.mul_le_mul_left _ hf
 · intro i;fin_cases i<;>rfl
theorem read(r:ptJ p h m nh)(u:p.ptK g w t h (aav h m) nh U):
  hEY (r.net g w t) (p.cost h*p.e) (p.cost h*1000)
   (p.e/1000) (M:=11168834) (r.ptZ u):=by
 have hh:0<p.cost h:=by have:=r.low;omega
 have hf:=r.slopeLow
 have ha:0<p.e:=by omega
 refine⟨r.m2I g w t,⟨by positivity,by positivity,?_⟩,r.box g w t,
  r.ptL u (r.pattern u),r.ptM u (r.pattern u),
  r.ptN u (r.pattern u),r.ptO u (r.pattern u),?_⟩
 · push_cast;field_simp
 intro i hi
 exact⟨1000*(i+1),r.level (r.pattern u) i,r.kEJ u hi⟩
end ptJ
end
end baw.avW.Mixed.dQE.kRE
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.n5E
open ahk.Geo baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{M C G:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:aeP (value M)}
variable{r:Bin}{l:List Bin}
variable[iρ:bpB]
theorem pqz{A:Check}(rule:cdr A)
  (ss:hEY N G C E rows)
  (hr:r.check=true)(q:pq9 N C rows r r.hi):
  gaW A rows r:=by
 intro p b h
 have hh:=hr
 simp only[Bin.check,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨h₀,hstop,hmax,h₁⟩,_⟩:=hh
 have hp:0<r.hi:=by omega
 exact rule (by omega) (by omega) (by omega) hp h (q.witness hr ss.left ss.right)
  le_rfl (ss.nh8 q (hKp Dp hp))
theorem prM{A:Check}(rule:cdr A)(ss:hEY N G C E rows)
  {f:ℕ}(first:r.first M f=true)(rt:Path A M r l)
  (co:prL r l=true)(firstAux:prc r.gap 1024 f=true):
  ∃i j,nh3 N C rows (aND f (r::l)) (r::l) i j∧j3L rows (fun k f=>prc j.gap k f=true) j.gap:=by
 have init:pq9 N C rows r r.lo:=by
  obtain⟨hs,hc,_⟩:=hFO (rt.valid r (by simp))
  have hl:r.lo=0:=by
   simp only[Bin.first,decide_eq_true_eq] at first
   exact first.1
  unfold pq9
  rw[hl,show rat 200 0=0 by norm_num[rat]]
  exact nhZ.empty hs hc (Dual.gcn _)
 obtain⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=rt.psk (A:=pq9 N C rows)
  (ajC:=aND f (r::l)) (fun a ha q=>pqz rule ss (rt.valid a ha) q)
  (fun a ha hk=>Or.inr ⟨a,ha,hk,rfl,rfl⟩) co init
  ⟨1024,f,⟨Or.inl ⟨rfl,rfl⟩,firstAux⟩,ahk.Certificate.a9e.start rows first⟩
 obtain⟨k,b,⟨hf,hg⟩,hh⟩:=h₇
 exact⟨i,j,⟨hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,⟨k,b,hf,hh⟩,h₈⟩,k,b,hg,hh⟩
end ahk.Certificate.a9e.n5E
end
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Geo.f2k
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{G C s w W M h j n D b₀:ℕ}{t:ℚ}
variable{rows:aeP (value M)}{H F:R}
variable{ajC:List (ℕ×ℕ)}{p:prb}
local notation "unitC" => baw.avW.factor
set_option backward.isDefEq.respectTransparency false in
theorem pra.ouV(m:pra N h b₀ rows)(pr:f2m N (h*b₀))
  (hs:value (s+215100)*88024<6499)(ht:j3L rows (aNJ ouZ) s)(hx:j3L rows (fun k f=>prc s k f=true) s)
  (hd:G≤b₀*W)(hW:1000*W≤15046*h)(hq:bbV N G (h*b₀)):
  pqM N (value (s+215100)*unitC (h*b₀)) G (h*b₀):=by
 refine⟨hq,?_,?_,?_⟩
 · by_contra he
   apply prg.nl8 m.pos m.scale ht hW
   intro i hi hr j hj
   rw[m.scale] at hj
   have ht':value (s+215100)*unitC (h*b₀)<(↑(b₀*(i+1):ℕ):ℚ):=by
    have hj':=(le_add_of_nonneg_right (show 0≤(j:ℚ)*(W:ℕ) by positivity)).trans_lt hj
    have hh':=mul_lt_mul_of_pos_left hj' (show 0<(b₀:ℚ) by exact_mod_cast m.step)
    unfold baw.avW.factor
    push_cast at hh' ⊢
    linarith only[hh']
   have hn:N.V (b₀*(i+1))≠ ⊥ := by
    intro h₁
    have he':=m.rank i hi
    rw[h₁,finrank_bot,lHd,Nat.cast_zero,mul_zero,zero_div] at he'
    exact hr.not_ge he'
   obtain⟨f,hf,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
   exfalso
   apply he
   refine⟨_,m.af6 i hi,ht',f,hf,hne,?_⟩
   exact m.box _ hf
 · intro F hf
   have ouv:=m.j4q ht hd hf hW prg
   have ouw:=m.j4q ht hd hf hW prh
   have ouG:=m.j4q ht hd hf hW prt
   have ouO:=m.j4q ht hd hf hW prE
   have ouP:=m.j4q ht hd hf hW prF
   have ouQ:=m.j4q ht hd hf hW prG
   have ouR:=m.j4q ht hd hf hW prH
   have ouS:=m.j4q ht hd hf hW prI
   have ouT:=m.j4q ht hd hf hW prJ
   have ouU:=m.j4q ht hd hf hW prK
   have oux:=m.j4q ht hd hf hW prj
   have ouy:=m.j4q ht hd hf hW prk
   have ouz:=m.j4q ht hd hf hW prl
   have ouA:=m.j4q ht hd hf hW prm
   simp only[prO,prP,pr0,psc,psd,pse,psf,psg,psh,psj,prQ,prR,prS,prT] at ouv ouw ouG ouO ouP ouQ ouR ouS ouT ouU oux ouy ouz ouA
   rw[owe,ou2,div_lt_iff₀ (by norm_num)]
   suffices 10000*ou3 (wt (fsQ slots) F) (wt (fsP slots) F)<110457*88024^2 by
    rw[div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast this
   unfold ou3
   unfold afQ at *
   norm_num
   by_cases hy12:34≤wt (fsP slots) F
   · clear * - ouz ouA hy12
     omega
   by_cases hy11:32≤wt (fsP slots) F
   · clear * - ouy hy12 hy11
     omega
   by_cases hy10:30≤wt (fsP slots) F
   · clear * - oux hy11 hy10
     omega
   by_cases hy9:29≤wt (fsP slots) F
   · clear * - ouU hy10 hy9
     omega
   by_cases hy8:28≤wt (fsP slots) F
   · clear * - ouT hy9 hy8
     omega
   by_cases hy7:27≤wt (fsP slots) F
   · clear * - ouS hy8 hy7
     omega
   by_cases hy6:26≤wt (fsP slots) F
   · clear * - ouR hy7 hy6
     omega
   by_cases hy5:25≤wt (fsP slots) F
   · clear * - ouQ hy6 hy5
     omega
   by_cases hy4:24≤wt (fsP slots) F
   · clear * - ouP hy5 hy4
     omega
   by_cases hy3:22≤wt (fsP slots) F
   · clear * - ouO hy4 hy3
     omega
   by_cases hy2:19≤wt (fsP slots) F
   · clear * - ouG hy3 hy2
     omega
   by_cases hy1:12≤wt (fsP slots) F
   · clear * - ouw hy2 hy1
     omega
   by_cases hy0:0≤wt (fsP slots) F
   · clear * - ouv hy1 hy0
     omega
   clear * - hy0
   omega
 intro F hf
 have he:h*b₀≤b₀*h:=by rw[Nat.mul_comm b₀]
 have ouD:=m.j4q ht he hf le_rfl prp
 obtain⟨d,fs,hd',ht',ha'⟩:=prc.use hx
 have cut₀:=m.ouW pr hd' ht' hf ha' ouD Dp Dp
 simp only[prd] at cut₀
 have ouB:=m.ouW (d:=6499) pr hs ht hf prn ouD Dp Dp
 have ouC:=m.ouW (d:=6499) pr hs ht hf pro ouD Dp Dp
 have ouE:=m.j4q ht he hf le_rfl prq
 have ouF:=m.j4q ht he hf le_rfl prr
 have ndB:=m.j4q ht he hf le_rfl prs
 have ouH:=m.ouW (d:=6499) pr hs ht hf pru ouD Dp Dp
 have ouI:=m.j4q ht he hf le_rfl prv
 have ouJ:=m.j4q ht he hf le_rfl prw
 have ouK:=m.j4q ht he hf le_rfl prx
 have ouL:=m.j4q ht he hf le_rfl pry
 have ouM:=m.j4q ht he hf le_rfl prz
 have ouN:=m.j4q ht he hf le_rfl prA
 have cut27:=m.j4q ht he hf le_rfl prB
 have cut28:=m.j4q ht he hf le_rfl prC
 have cut29:=m.j4q ht he hf le_rfl prD
 simp only[prU,prV,prW,prX,prY,prZ,pr1,pr2,pr3,pr4,pr5,pr7,pr8,pr9,psa,psb] at ouB ouC ouD ouE ouF ndB ouH ouI ouJ ouK ouL ouM ouN cut27 cut28 cut29
 have hindex:wt (fsP slots) F≤2*wt (fsQ slots) F:=by
  apply Finset.sup_le
  intro e he
  have hle:fsQ slots e≤wt (fsQ slots) F:=Finset.le_sup (f:=fsQ slots) he
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
  unfold fsP fsQ
  omega
 unfold afQ at *
 constructor
 · clear * - ouE
   omega
 · clear * - ouD hindex
   omega
 · intro hy
   have hx:wt (fsQ slots) F=1:=by
    clear * - ouD hy hindex
    omega
   refine⟨hx.le,?_⟩
   have hb:wt (fsT slots 1) F≤5:=by
    clear * - hx hy cut28
    omega
   by_cases h0:wt (fsT slots 1) F=0
   · clear * - ouJ hx hy h0
     omega
   by_cases h1:wt (fsT slots 1) F=1
   · clear * - ouK hx hy h1
     omega
   by_cases h2:wt (fsT slots 1) F=2
   · clear * - ouL hx hy h2
     omega
   by_cases h3:wt (fsT slots 1) F=3
   · clear * - ouM hx hy h3
     omega
   by_cases h4:wt (fsT slots 1) F=4
   · clear * - ouN hx hy h4
     omega
   by_cases h5:wt (fsT slots 1) F=5
   · clear * - cut27 hx hy h5
     omega
   clear * - hb h0 h1 h2 h3 h4 h5
   omega
 · clear * - ndB
   omega
 · clear * - ouF
   omega
 · clear * - cut29 hindex
   omega
 · clear * - ouB ouC ouH ouI cut₀
   omega
theorem prN{Eₘ:ℚ}{L:aeP (value 11168834)}
  (m:pra N h b₀ L)(pr:f2m N (h*b₀))(hd:G≤b₀*W)(hW:1000*W≤15046*h)
  (hFy:ahk.Geo.hEY N G (h*b₀) Eₘ L):
  ∃i j,hD7 N G (h*b₀) Eₘ L 5201012 (bp0::kRQ) i j:=by
 obtain⟨i,j,a,aux⟩:=n5E.prM
  (A:=hJz.hKa) (by
   intro m q s δ v p b L hs hd hds hv ht hp hq hslice
   exact hJz.hKa.pay hs hd hds hv ht hp hq hslice)
  hFy n5H n8n (by decide+kernel) (by decide+kernel)
 exact⟨i,j,hFy,a,m.ouV pr (ou1 a.aTj (by decide+kernel))
  (ot1 a.good) aux hd hW hFy.weights⟩
end ahk.Certificate.a9e
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW.Mixed.dQE.kRE
open baw.baA ahk ahk.Geo ahk.Geo.f2k
open ahk.Certificate.a9e ahk.Certificate.a9e.Section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (dZ1)
open a6C (L)
open scoped Classical
variable[iρ:bpB]
variable{p:Bracket}{h m nh:ℕ}{g:a5j}{t:Finset K}{w:K}{U:Submodule L dZ1}
theorem ptJ.ajs(r:ptJ p h m nh)(u:p.ptK g w t h (aav h m) nh U):
  pra (r.net g w t) (p.cost h) 1000 (r.ptZ u):=by
 have link:=r.pattern u
 refine⟨lt_of_lt_of_le (by decide) r.low,by decide,link.weight,r.box g w t,?_,?_⟩
 · intro i hi
   rw[link.num] at hi
   exact Nat.mul_le_mul_left _ hi
 intro i hi
 rw[link.num] at hi
 rw[link.rank]
 have hr:=r.kEJ u hi
 rw[Fin.prod_univ_two] at hr
 norm_num[ptT] at hr
 simp only[Certificate.a9e.lHd,bpB.b,Nat.cast_add,Nat.cast_one]
 exact hr
theorem ptJ.select(r:ptJ p h m nh)(u:p.ptK g w t h (aav h m) nh U)
  (lo:2000≤p.e)(hi:p.e≤15045):
  ∃i j,hD7 (r.net g w t) (p.cost h*p.e) (p.cost h*1000)
   (p.e/1000) (r.ptZ u) 5201012 (bp0::kRQ) i j:=by
 let W:=(p.cost h*p.e+999)/1000
 apply prN (r.ajs u) (W:=W) _ _ _ (r.read u)
 · refine⟨g,w,t,p.cost h*p.e,ptT,?_,fun _ _=>Iff.rfl⟩
   have hh:=Nat.mul_le_mul_left (p.cost h) lo
   linarith only[hh]
 · unfold W;omega
 unfold W
 have:=r.place.1
 have:=r.ok.2.1
 have h₀:999≤p.cost h:=by have hh:=r.place.1;unfold Bracket.cost;omega
 have hh:=Nat.mul_le_mul_left (p.cost h) hi
 omega
def kR9:Bracket:= ![kRL,kRM,kRS] iρ.pick
theorem pwU:kR9.b=bpB.b∧2000≤kR9.e∧kR9.e≤15045:=by
 rcases iρ with ⟨k⟩
 fin_cases k<;>decide
theorem pwT{i:Bin}(hi:i∈bp0::kRQ):
  median<value i.stop∧i.hi≤8100:=by
 have hl:(bp0::kRQ).all (fun i=>decide (900000< i.stop∧i.hi≤8100))=true:=
  by decide+kernel
 obtain⟨h1,h2⟩:=of_decide_eq_true (List.all_eq_true.mp hl _ hi)
 refine⟨?_,h2⟩
 unfold median value Certificate.rat
 exact div_lt_div_of_pos_right (by exact_mod_cast h1) (by norm_num)
structure kRY(g:a5j) (w:K) (t:Finset K) (h:ℕ) (N:Net Ω (Fin 5))
  (rows:aeP (value 11168834))(i j:Bin)(cut:K→Ideal R):Prop where
 data:baE.gip.Agreement g w t h
 size:264940000000000000=t.card
 low:1097≤h
 high:h≤1144
 sel:hD7 N (kR9.cost h*kR9.e) (kR9.cost h*1000)
  (kR9.e/1000) rows 5201012 (bp0::kRQ) i j
 akt:∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0
 reg:Regular N (kR9.cost h*1000) i j g w t
  (kR7 N (kR9.cost h*1000) i t cut) cut
theorem kR6(ha:baE.gip.Agreement g w t h)(hn:264940000000000000=t.card)
  (hl:1097≤h)(hh:h≤1144)(hs:kR9.aCO g w t h m):
  ∃N rows i j cut,kRY g w t h N rows i j cut:=by
 obtain⟨ok,rate,nh,U,u⟩:=hs
 obtain⟨link,lo,hi⟩:=pwU
 rw[link] at u
 have rwB:bpB.b-1=bpB.tail:=by unfold bpB.b;omega
 rw[rwB] at u
 have s:ptJ kR9 h m nh:=⟨ok,⟨hl,hh⟩,rate,link,by omega,u.hi⟩
 obtain⟨i,j,loc⟩:=s.select (g:=g) (t:=t) (w:=w) (U:=U) u lo hi
 obtain⟨cut,ac⟩:=nYf (kR9.cost h*1000) (nUZ j) (g:=g) (w:=w)
  (N:=s.net g w t) (Γ:=t) (fun _ hz=>s.sample hz)
 exact⟨_,_,i,j,cut,ha,hn,hl,hh,loc,fun _ hz=>s.sample hz,
  ac.keep (pwT loc.hFQ.row).1⟩
def pwR:Prop:=
 ∀{g:a5j} {w:K} {t:Finset K} {h:ℕ} {N:Net Ω (Fin 5)}
  {rows:aeP (value 11168834)}{i j:Bin}{cut:K→Ideal R},
  kRY g w t h N rows i j cut→False
open baw.Lift.d3g
theorem pwS(a:pwR):
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K},Chord r g t B V F a w →
  264940000000000000=t.card →
  (∀z∈t,178276≤(marks r (g z)).card) →
  a+1097≤B.natDegree→B.natDegree+a≤1144 →
  d3i B≤B.natDegree+a →
  kR9.aCO g w t (B.natDegree+a) (d3i B)→False:=by
 intro r g t B V F j w c hT hm lo hi _hs abd
 have ha:baE.gip.Agreement g w t (B.natDegree+j):=
  ⟨r,B,V,F,j,c,hm,by omega,le_rfl,by omega⟩
 obtain⟨_,_,_,_,_,sc⟩:=kR6 ha hT (by omega) hi abd
 exact a sc
end baw.avW.Mixed.dQE.kRE
end
end
end
section
namespace ahk.Certificate.a9e.a9c.aAy.gil
open ahk.Dual
/-- Integer multipliers.  The first and third fields apply to degree at most four. -/
structure Config where
 old4:ℕ
 old5:ℕ
 hot4:ℕ
 hot5:ℕ
def allowed(k:ℕ):Prop:=k=9∨k=10∨k=11∨k=15
instance (k:ℕ):Decidable (allowed k):=by unfold allowed;infer_instance
def family(k:ℕ):ℕ:=if k=15 then 11 else k
def lEe(k:ℕ):ℕ:=
 if k=9 then 417619641 else if k=15 then 668300000 else 265*unit
def mTQ(w:Span)(k:ℕ):ℕ:=
 if k=9 then w.C else if k=10 then min w.C w.h else if k=11 then w.H else w.h
def upper(w:Span)(k:ℕ):ℕ:=
 if k=9 then 2*w.C else if k=10 then w.g else if k=11 then 2*w.H else 2*w.h
/-- Earlier k=11 tables used max H reverse.  The two new front cases use H or h. -/
def aQI(w:Span)(k:ℕ):Span:=
 {w with H:=if k=15 then w.h else w.H,reverse:=0}
def Config.legacy(c:Config)(p:af2)(k d:ℕ):ℕ:=
 let n:=gbM d
 «over» ((if k=10 then c.old5 else c.old4) * gb1 (p.tax.L₀*n)) n
def Config.aE7(c:Config)(p:af2)(k l d:ℕ):ℕ:=
 let a:=c.legacy p k d
 if k=10 then max a (m8y c.hot5 13500 p.tax.L₀ l d)
 else if k=11 then max a (m8y c.hot4 14900 p.tax.L₀ l d)
 else a
def Config.cost(c:Config)(p:af2)(k l d:ℕ):ℕ:=
 if k=10 then c.aE7 p k l d else max (c.aE7 p k l d) (times (225*c.old4) l)
def m8w(p:af2)(w:Span)(d:ℕ):ℕ:=
 hEQ.project p (hEQ.hEc w) (gbM d) w.C
def f0B(a:bGG)(k l u hi top:ℕ):bGG:=
 let sz:=max (aos unit top) (aos a.q (hi*500000))
 let b:=max a.direct (u+times (l/2) sz)
 {a with direct:=b,h:=if k=9 then 0 else b,fee:=top}
def ticket(p:af2)(w:Span)(k l u d:ℕ):bGG:=
 f0B (p.direct (aQI w k) (family k) l u (mTQ w k)
  (lEe k) (m8w p w d)) (family k) l u p.hi (lEe k)
def agv(a:bGG)(k l hi:ℕ):Quote:=
 if k=10 then hHR.extend ((hHR.m8x 10 a).quote hi) a.g l
 else hHR.extend (a.quote hi) 0 0
def m60(k l:ℕ):ℕ→ℕ
 | 0=>0
 | 1=>if k=9 then 0 else l/2
 | 2 | 3=>l/2
 | 4=>if k=10 then l else 0
 | _=>0
def m61(k u:ℕ):ℕ→ℕ
 | 1=>if k=9 then 0 else u
 | 2=>u
 | _=>0
def Config.bid(c:Config)(p:af2)(k:ℕ)(w:Span)(l d:ℕ):
  Quote×(ℕ→ℕ):=
 let u:=c.cost p k l d
 let a:=ticket p w k l u d
 ({agv a k l p.hi with one:=m60 k l},m61 k u)
def Config.hO8(c:Config)(p:af2)(k:ℕ):gik where
 afq w:=upper w k
 quote w l d _ _:=c.bid p k w l d
def initial(m:avX)(s:Script):Part:=
 ⟨0,m.n,unit,if s.kind=15 then s.first else 2*(m.row m.n).C,0⟩
/-- A script for this kernel is independent of the legacy program's script list. -/
def Config.fits(c:Config)(m:avX)(sc:Score)(s:Script):Bool:=
 (c.hO8 m.law s.kind).run m sc s 30 (initial m s) 0
end ahk.Certificate.a9e.a9c.aAy.gil
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.gil
open ahk.Dual
variable{p:af2}{w:Span}{e:Entry}{k l u cap top q d:ℕ}
def grade(k:ℕ):Family:=if k=9 then .base else .front
def source(e:Entry)(k:ℕ):Entry:={e with family:=if k=10 then .weak else grade k}
def output(e:Entry)(k:ℕ):Entry:={e with family:=grade k}
def extra(e:Entry)(k:ℕ):ℚ:=if k=10 then e.G else 0
theorem m9n(f:Curve p w e k l u cap top q)(c:Component p w e):
  (f0B (p.direct w k l u cap top q) k l u p.hi top).Covers e:=by
 let a:=p.direct w k l u cap top q
 let sz:=max (aos unit top) (aos q (p.hi*500000))
 have b:=f.covers c
 have hs:val unit*e.N≤e.N:=by norm_num[unit,val,rat]
 have hq:e.Q≤value (p.hi*500000):=c.pay.trans_eq (by unfold value rat;push_cast;ring)
 have hc:val sz*e.N≤1:=m9m (aCA c.points hs f.lLj)
  (aCA c.points f.child hq)
 have hd:val (max a.direct (u+times (l/2) sz))*e.N≤e.H:=by
  apply maximum c.points b.direct
  rw[val_add,add_mul]
  have hl:=mul_le_mul_of_nonneg_right (gcj (l/2) sz) c.points
  rw[mul_assoc] at hl
  have hv:=hl.trans (mul_le_mul_of_nonneg_left hc (gcn _))
  linarith only[hv,f.under,f.g,m63 l]
 unfold f0B
 dsimp only
 refine⟨b.nonneg,b.hLi,b.child,b.base,?_,hd,b.reverse,b.jet,b.height,f.lLj,b.first,?_⟩
 · change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N≤e.h
   split
   · simpa using c.left.2
   exact hd.trans_eq (f.front (by assumption)).1.symm
 change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N≤val (if k=10 then w.h else if k=11 then w.J else w.H)
 split
 · simp only[val_zero,zero_mul]
   exact gcn _
 exact hd.trans (f.front (by assumption)).2
private theorem m9o{a₀:bGG}(a:a₀.Covers (source e 10)):
  (hHR.m8x 10 a₀).Covers (output e 10):=by
 simp only[hHR.m8x,if_pos rfl]
 refine⟨a.nonneg,a.hLi,a.child,?_,a.left,a.direct,a.reverse,?_,a.height,a.fee,?_,a.second⟩
 · change value 0*e.N≤0
   simp[value,rat]
 · change value 0≤0
   exact val_zero.le
 change value 0*e.N≤_
 rw[show value 0=0 by norm_num[value,rat],zero_mul]
 exact gcn _
theorem m62{x:Quote}{z:ℚ}{b t:ℕ→ℕ}(hx:aAy.gih x e z)
  (hb:∀j,value (b j)+value (t j)*e.N≤coord j (aAy.row e z j)):
  gii {x with one:=b} t e z:=by
 refine⟨?_,hb⟩
 intro j
 have a:=hx j
 refine⟨a.nonneg,a.hLi,a.child,a.slope,?_,a.count⟩
 intro i
 by_cases hh:i=j
 · subst i
   change value (if j=j then b j else 0)≤_
   rw[if_pos rfl]
   exact(le_add_of_nonneg_right (mul_nonneg (gcn _) a.nonneg)).trans (hb j)
 simpa only[hHT,if_neg hh] using a.base i
private theorem added(hg:val l≤e.G)(hu:e.G/2+val u*e.N≤e.H)
  (hj:e.G/2≤e.J)(h₀:0≤e.J)(k:ℕ):
  ∀j,value (m60 k l j)+value (m61 k u j)*e.N ≤
   coord j (aAy.row (output e k) (extra e k) j):=by
 have h:val (l/2)+val u*e.N≤e.H:=by linarith only[m63 l,hg,hu]
 have t:val (l/2)≤e.J:=by linarith only[m63 l,hg,hj]
 have zero:value 0=0:=by norm_num[value,rat]
 rintro (_|_|_|_|_|i)
 · by_cases hk:k=9 <;>
    simp[m60,m61,zero,coord,row,Entry.g,output,grade,hk,Family.gcl]
 · by_cases hk:k=9
   · subst k
     change value 0+value 0*e.N≤0
     rw[zero,zero_mul,add_zero]
   simp only[m60,m61,if_neg hk,coord,row,Entry.h,output,grade]
   exact h
 · exact h
 · change value (l/2)+value 0*e.N≤e.J
   rwa[zero,zero_mul,add_zero]
 · change value (if k=10 then l else 0)+value 0*e.N≤extra e k
   simp only[extra,zero,zero_mul,add_zero]
   split
   · exact hg
   exact zero.le
 change value 0+value 0*e.N≤e.J
 rwa[zero,zero_mul,add_zero]
def gaW(p:af2)(e:Entry)(w:Span)(k l u d:ℕ):Prop:=
 Curve p (aQI w k) (source e k) (family k) l u (mTQ w k) (lEe k) (m8w p w d)
theorem gaW.sound(h:gaW p e w k l u d)
  (hc:Component p (aQI w k) (source e k)):
  gii {agv (ticket p w k l u d) k l p.hi with one:=m60 k l}
   (m61 k u) (output e k) (extra e k):=by
 have a:(ticket p w k l u d).Covers (source e k):=m9n h hc
 refine m62 ?_ (added h.g h.under hc.abu hc.other k)
 by_cases hk:k=10
 · subst k
   simp only[agv,if_pos rfl,extra]
   exact hHS ((m9o a).gx6 hc.pay) a.base h.g
 have h₁:source e k= output e k:=by simp only[source,if_neg hk,output]
 have h₂:=a.gx6 hc.pay
 rw[h₁] at h₂
 simp only[agv,extra,if_neg hk]
 exact hHS h₂ (by simp[value,rat]) (by simp[value,rat])
end ahk.Certificate.a9e.a9c.aAy.gil
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.gil
open ahk.Dual
variable{p:af2}{w:Span}{e:Entry}{k l u cap top q:ℕ}
def m6Z(l j:ℕ):=if j=0 then l else m60 10 l j
theorem m6Y(f:Curve p w e k l u cap top q)(c:Component p w e)(hk:12≤k):
  let a:=p.direct w k l u cap top q
  gii {hHR.extend (a.quote p.hi) a.g l with one:=m6Z l}
   (m61 10 u) e e.G:=by
 have hg:e.g=e.G:=(f.jet (by omega)).1
 have hh:e.h=e.H:=(f.front (by omega)).1
 have a:=f.covers c
 refine m62 (hHS (a.gx6 c.pay) (a.base.trans_eq hg) f.g) ?_
 have h:val (l/2)+val u*e.N≤e.H:=by linarith only[m63 l,f.g,f.under]
 have t:val (l/2)≤e.J:=by linarith only[m63 l,f.g,c.abu]
 rintro (_|_|_|_|_|i)
 · change val l+val 0*e.N≤e.g
   rw[val_zero,zero_mul,add_zero,hg]
   exact f.g
 · exact h.trans_eq hh.symm
 · exact h
 · change val (l/2)+val 0*e.N≤e.J
   rwa[val_zero,zero_mul,add_zero]
 · change val l+val 0*e.N≤e.G
   rw[val_zero,zero_mul,add_zero]
   exact f.g
 change val 0+val 0*e.N≤e.J
 rw[val_zero,zero_mul,add_zero]
 exact c.other
end ahk.Certificate.a9e.a9c.aAy.gil
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.gil
open ahk.Dual
variable{p:af2}{w:Span}{e:Entry}{k l u cap top q d:ℕ}
variable{m:avX}{c:Config}{s:Script}{sc:Score}{a:Part}
/-- Shared facts about samples.  No 215000 bound on the clock is used. -/
structure f8O(m:avX) (r:Entry):Prop where
 start:val (m.tick 0)≤r.t
 stop:r.t≤val (m.tick m.n)
 degree:1≤r.G
 count:0≤r.N
 af6:r.N≤265
 aDc:0≤r.Q
 pay:r.Q≤rat 200 m.law.hi
 control:val m.law.tax.s*r.Q≤r.H
 low:r.G/2≤r.H
 abu:r.G/2≤r.J
 tax:0< m.law.tax.C
def m8A(p:af2)(e:Entry):Prop:=
 ∀x≥e.G,hEQ.gaY p e (fun _=>gbL x)
def Config.factor(c:Config)(k:ℕ):ℕ:=if k=10 then c.old5 else c.old4
structure Profile(c:Config) (p:af2) (e:Entry) (k:ℕ):Prop where
 kind:allowed k
 bound:e.N≤val (lEe k)
 m8W:k≠10→e.G/2+val (225*c.old4)*e.G*e.N≤e.H
 legacy:∀x≥e.G,e.G/2+m7d (c.factor k) p.tax.L₀ x*e.N≤e.H
 hot5:k=10→ ∀x≥e.G,75≤e.G∨73≤x →
  e.G/2+m7d c.hot5 13500 x*e.N≤e.H
 hot4:k=11→ ∀x≥e.G,75≤e.G∨73≤x →
  e.G/2+m7d c.hot4 14900 x*e.N≤e.H
theorem Config.m8V(c:Config)(p:af2)(k d:ℕ):
  val (c.legacy p k d)≤ m7d (c.factor k) p.tax.L₀ (val d):=by
 unfold m7d legacy factor
 apply(le_div_iff₀ (gbO _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (gbN _) (gcn _))
 apply le_trans (gbW _ _)
 rw[gcp]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply gb2
 rw[gcp]
 exact mul_le_mul_of_nonneg_left (gbN _) (Nat.cast_nonneg _)
theorem Profile.aE7(h:Profile c p e k)(hz:0≤e.N)(hl:val l≤e.G)(hd:e.G≤val d):
  e.G/2+val (c.aE7 p k l d)*e.N≤e.H:=by
 have ha:=(add_le_add le_rfl (mul_le_mul_of_nonneg_right (c.m8V p k d) hz)).trans (h.legacy _ hd)
 unfold Config.aE7
 split
 · exact m8U hz hl hd ha (h.hot5 ‹_›)
 split
 · exact m8U hz hl hd ha (h.hot4 ‹_›)
 exact ha
theorem Profile.cost(h:Profile c p e k)(hz:0≤e.N)(hl:val l≤e.G)
  (hd:e.G≤val d):e.G/2+val (c.cost p k l d)*e.N≤e.H:=by
 have h₀:=h.aE7 hz hl hd
 unfold Config.cost
 split
 · exact h₀
 next hk=>
  have he:=(gcj (225*c.old4) l).trans (mul_le_mul_of_nonneg_left hl (gcn _))
  have hv:=(add_le_add le_rfl (mul_le_mul_of_nonneg_right he hz)).trans (h.m8W hk)
  rcases le_total (c.aE7 p k l d) (times (225*c.old4) l) with hs|hs
  · rwa[max_eq_right hs]
  rwa[max_eq_left hs]
structure m8T(w:Span) (e:Entry) (k:ℕ):Prop where
 main:e.H≤val w.C
 weak:k=10→e.G≤val w.g∧e.H≤val w.h
 avN:k=11→e.H≤val w.H
 thin:k=15→e.H≤val w.h
def Corners(m:avX)(e:Entry)(k:ℕ):Prop:=
 ∀i≤ m.n,e.t≤val (m.tick i)→m8T (m.row i) e k
theorem m8T.afq(h:m8T w e k)(hk:allowed k)(hl:e.G/2≤e.H):
  e.G≤val (upper w k):=by
 have twice (n:ℕ) (hn:e.H≤val n):e.G≤val (2*n):=by
  rw[gcp];norm_num;linarith only[hl,hn]
 rcases hk with rfl|rfl|rfl|rfl
 · exact twice _ h.main
 · exact(h.weak rfl).1
 · exact twice _ (h.avN rfl)
 exact twice _ (h.thin rfl)
theorem m8T.height(h:m8T w e k)(hk:allowed k):
  e.H≤val (mTQ w k):=by
 rcases hk with rfl|rfl|rfl|rfl
 · exact h.main
 · change e.H≤val (min w.C w.h)
   rw[val_min]
   exact le_min h.main (h.weak rfl).2
 · exact h.avN rfl
 exact h.thin rfl
theorem m8T.charge(h:m8T w e k)(h₀:0<e.H)
  (h₁:0≤e.N)(h₂:0≤e.Q)(ht:0<p.tax.C)
  (hj:m8A p e)(ha:val w.start≤e.t)(hb:e.G≤val d):
  val (m8w p w d)*e.N≤e.Q:=by
 have hc:0<w.C:=by
  by_contra! hn
  have h₃:=h₀.trans_le h.main
  rw[Nat.eq_zero_of_le_zero hn,val_zero] at h₃
  exact lt_irrefl _ h₃
 exact(hj _ hb).aav ht h₁ h₂ ha hc h.main
  (fun _=>⟨gbO _,gbN _⟩)
theorem f8O.positive(h:f8O m e):0<e.H:=by linarith only[h.degree,h.low]
theorem f8O.aKV(h:f8O m e)(hp:Profile c m.law e k)
  (ho:m8T w e k)(hj:m8A m.law e)
  (ha:val w.start≤e.t)(hl:val l≤e.G)(hd:e.G≤val d):
  gaW m.law e w k l (c.cost m.law k l d) d:=by
 refine⟨ho.charge h.positive h.count h.aDc h.tax hj ha hd,hl,ho.height hp.kind,hp.bound,
  hp.cost h.count hl hd,?_,?_⟩
 · intro hh
   rcases hp.kind with rfl|rfl|rfl|rfl
   · exact(hh.1 rfl).elim
   · exact⟨rfl,(ho.weak rfl).1⟩
   · exact(hh.2 rfl).elim
   exact(hh.2 rfl).elim
 intro hh
 rcases hp.kind with rfl|rfl|rfl|rfl
 · exact(hh rfl).elim
 · exact⟨rfl,(ho.weak rfl).2⟩
 · refine⟨rfl,?_⟩
   change e.H≤val (max w.H 0)
   rw[Nat.max_zero];exact ho.avN rfl
 refine⟨rfl,?_⟩
 change e.H≤val (max w.h 0)
 rw[Nat.max_zero];exact ho.thin rfl
theorem f8O.valid(h:f8O m e)(hp:Profile c m.law e k)
  (ho:Corners m e k)(hj:m8A m.law e):
  (c.hO8 m.law k).Valid m (output e k) (extra e k):=by
 have H (a:Part) (ha:gik.gaT m a (output e k)):
   m8T (m.aEe a) e k:=by
  have z:=ho _ ha.stop ha.after
  exact⟨z.main,z.weak,z.avN,z.thin⟩
 have U (a:Part) (ha:gik.gaT m a (output e k)):
   e.G≤val (upper (m.aEe a) k):=(H a ha).afq hp.kind h.low
 refine⟨U,?_⟩
 intro a ha v y _
 have hd:e.G≤val ((c.hO8 m.law k).top m a):=by
  rw[gik.top,val_min]
  exact le_min ha.far (U a ha)
 have hh:=h.aKV hp (H a ha) hj ha.before ha.aN9 hd
 apply hh.sound
 exact⟨h.count,h.af6,ha.after,h.pay,h.control,by change 0≤e.G;linarith only[h.degree],
  h.positive.le,by change 0≤e.J;linarith only[h.degree,h.abu],h.abu⟩
theorem f8O.kRt(h:f8O m e)(hp:Profile c m.law e s.kind)
  (ho:Corners m e s.kind)(hj:m8A m.law e)
  (hi:s.kind=15→2*(m.row m.n).h≤ s.first)
  (hc:c.fits m sc s=true):
  gij sc (output e s.kind) (extra e s.kind):=by
 apply(h.valid hp ho hj).sound _ hc
 refine⟨Nat.zero_le _,le_rfl,h.start,h.stop,val_unit.le.trans h.degree,?_⟩
 have fr:=ho _ le_rfl h.stop
 change e.G≤val (if s.kind=15 then s.first else 2*(m.row m.n).C)
 split
 next hl=>
  apply le_trans _ (val_le.mpr (hi hl))
  rw[gcp];norm_num;linarith only[h.low,fr.thin hl]
 rw[gcp];norm_num;linarith only[h.low,fr.main]
end ahk.Certificate.a9e.a9c.aAy.gil
end
end
section
/-! Derived from RevisedCatalog away_cost72 and Panel72.away. -/
noncomputable section
namespace ahk.Dual
open Plane aae
variable{x g h a₁ b H n N j:ℚ}{P:Phase}
theorem t54{ρ:ℚ}(hρ:1/100≤ρ)(hg:1≤g)(hu:rQa g≤3252)(hh:g/2≤h)
  (ha:a₁≤1000000)(hb:2*a θ*b≤4*ρ*h)(hH:0≤H)(hn:0≤n)
  (hx:0≤x)(hd:x*rQa g≤a5d (P.L*rQa g))(ht:x*(8*h)≤1)
  (hc:N≤(g+1)/θ*H+(p*b+a₁)*n):
  x*N≤rQb x*H+(p*ρ+x)*n:=by
 have hs:(1:ℚ)/200≤ρ*h:=by
  have h₃:=mul_le_mul_of_nonneg_right hρ (show 0≤h by linarith only[hg,hh])
  linarith only[hg,hh,h₃]
 have hρ₀:0≤ρ:=by linarith only[hρ]
 have h₁:p*b+a₁≤8*h*p*ρ:=by
  norm_num[a,θ,p] at hb ⊢
  linarith only[hg,hh,hb,ha,hs]
 have h₂:x*(p*b+a₁)≤p*ρ+x:=by
  linarith only[hx,mul_le_mul_of_nonneg_left h₁ hx,
   mul_le_mul_of_nonneg_right ht (mul_nonneg p_pos.le hρ₀)]
 linarith only[mul_le_mul_of_nonneg_left hc hx,
  mul_le_mul_of_nonneg_right (rQh hg hu hx hd) hH,mul_le_mul_of_nonneg_right h₂ hn]
end ahk.Dual
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw.baA abk.Geometry ahk.Dual ahk.aae
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ C:Ideal R}{F Q N D:R}{d a b:ℕ}{P:Phase}
variable{s:K}{G:a5j}{Γ:Finset K}{z:Entry}{x:ℚ}
theorem hHL.t53{ρ:ℚ}(hρ:1/100≤ρ)(c:hHL C P G s Γ)(q:baC Z₀ F d)
  (hd:dim Z₀=3)(hg:a7k Z₀≤z.G)(hh:z.G/2≤z.H)
  (u:rP6 Q N D (bbh F) (bbi F) a b)(hn:Q∉C)
  (hQ:∀v∈Γ,MvPolynomial.aeval (point G s v) Q=0)
  (ha:(a:ℚ)≤1000000)(hb:2*Plane.a θ*b≤4*ρ*z.H)
  (hc:57/10000*hFx C≤z.G):
  Certificate.a9e.a9c.hEk.Card.hEj (hF6 C c.size.le Γ.card) ρ P (val 101000000*(z.G/θ)) z.H:=by
 have hρ₀:0≤ρ:=by linarith only[hρ]
 have h₁:=(q.one_le hd u.vertical).trans hg
 rcases le_total (rQa z.G) 3252 with hD|hD
 · obtain⟨t,h,pk,ht,hΓ⟩:=c.aqR
   intro x hx h₀ h₂
   have hy:=rQe (P:=P) h₁ hx h₀
   have hz:=mul_nonneg p_pos.le hρ₀
   have hu:=qqV c.prime c.size c.dGM c.small c.afs pk ht hΓ hx hy
    (show x≤p*ρ+x from le_add_of_nonneg_left hz)
   have ht':x*Γ.card≤rQb x*(bb9*hFY C+hF3 C)+(p*ρ+x)*hFx C:=by
    apply hu
    intro J hj hdJ hl he hs hv hn' Γ' hsub hg'
    by_cases hm:Q∈J
    · have ha₀:=q.rP8 hd hg u c.prime c.size hn hj hdJ hl hs he hm
      have ad3:=rQK hj hdJ hs hv hg' pk ht (hsub.trans hΓ) hn'
       (rQc h₁ ha (hF5 c.size.le) hc c.reverse ha₀)
      exact(rQg h₁ hD c.weight (hGJ hdJ.le) (Nat.cast_nonneg _) hx h₀ ad3).trans
       (le_add_of_nonneg_right (mul_nonneg (add_nonneg hz hx) (ggN hdJ.le)))
    exact t54 hρ h₁ hD hh ha hb (hGJ hdJ.le) (ggN hdJ.le) hx h₀ h₂
     (q.away hd hg u hj hdJ hs he hm hg' (fun v hv=>hQ v (hsub hv)))
   apply rQL c.size.le hx (mul_nonneg p_pos.le (add_nonneg (rQQ c.size.le) (mul_nonneg hρ₀ (hF5 c.size.le))))
   rw[rQs] at ht'
   change _≤p*(hFY C+ρ*hFx C)+x*(hFx C+800000*hF3 C)
   have h₃:rQb x≤1:=min_le_left _ _
   have h₄:rQb x≤800000*x:=min_le_right _ _
   linarith only[ht',mul_le_mul_of_nonneg_right h₃ (mul_nonneg p_pos.le (rQQ c.size.le)),
    mul_le_mul_of_nonneg_right h₄ (rQR c.size.le)]
 exact Certificate.a9e.a9c.hEk.hHP (c.aNK.mono hD) (lt_of_lt_of_le (by norm_num) (rQf h₁)) hρ₀
end ahk.Geo
end
end
section
/-! Near-window versions of Incident.high, Incident.low and Incident.flatValue.
    Count20 and Projector20 use only the near-window clock. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.Flow ahk.Dual
open scoped Classical
variable{C:ℕ}{N:Net Ω (Fin 5)}{i j:Bin}{p:f8P}
 {J:Ideal R}{E ρ r:ℚ}{g:a5j}{w:K}{t:Finset K}
 {e:Dual.Entry}{c:Children N C i j}
 {u:Batch c g w t E e}{P:Ideal R}{F Q U D:R}{d:ℕ}
def aAy.kRC.m8A(law:af2)(e:Entry):Prop:=
 ∀x≥e.G,hEQ.gaY law e (gbv x)
structure hGj(u:Batch c g w t E e) (p:f8P) (P:Ideal R) (ρ:ℚ):Prop where
 screen:hHM u p ρ
 count:hEP u
 parent:Parent P false
 view:dim (ggH P)=3
 aCG:∀J∈u.nodes,P≤J
 pos:0<e.G
 abu:e.G/2≤e.H
 degree:a7k P≤e.G
 first:hDJ P≤4*ρ*e.H
 second:ggq P≤300000
 base:1/100≤ρ
namespace hGj
variable(v:hGj u p P ρ)
include v
theorem narrow(q:baC P F d):
  (bbf F:ℚ)≤1000000∧2*Plane.a θ*bbg F≤4*ρ*e.H:=by
 have hd:(1:ℚ)≤d:=by exact_mod_cast q.pos
 have hp:0<2*θ-θ^2:=by norm_num[θ]
 constructor
 · have ht:=(q.h5y v.parent.prime v.parent.size v.view).trans v.second
   have h₃:=mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (bbf F)) hd) hp.le
   norm_num[θ] at ht h₃
   linarith only[h₃,ht]
 rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
 exact(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbg F)) hd) hp.le).trans
  ((q.aRU v.parent.prime v.parent.size v.view).trans v.first)
theorem aCv(q:baC P F d)(a:Flow.pud P F Q U D)
  (hj:J∈u.nodes)(hd:c.dim J=1)(hr:hEQ.gaV e r)
  (π:hHL J p.ag9.law.phase g w (u.fibre J))(hn:Q∉J):
  hEk.Card.hEj (hF6 J π.size.le (u.fibre J).card)
   ρ p.ag9.law.phase (value 101000000*(e.G/θ)) e.H:=by
 obtain⟨ha,hb⟩:=v.narrow q
 apply π.t53 v.base q v.parent.size v.degree v.abu a.polar hn _ ha hb
 · rw[mul_comm]
   apply v.count J hj hd
   refine⟨hr.1,by norm_num,?_⟩
   have h₁:=hr.1
   norm_num[Dual.val,unit,rat] at h₁ ⊢
   linarith only[h₁]
 intro z hz
 exact a.eval q.free _ _ _ (π.afs z hz _ (v.aCG J hj q.mem))
theorem low(q:baC P F d)(a:Flow.pud P F Q U D)(hn:Q∉P)
  (hy:bbi F=1)(hx:bbh F≤6):
  aAy.gil.m8A p.ag9.law e:=by
 intro x hg
 apply v.screen _ (fun _ _=>gbO _)
 intro J hj hd r hr π
 by_cases hm:Q∈J
 · have h₀:=π.rQr q v.parent.prime v.parent.size v.parent.dGM
    (v.aCG J hj) a.polar hn hm v.degree hy hx x hg
   exact hEk.hHP h₀ (mul_pos (val_pos (by decide)) (gbO _))
    (by linarith only[v.base])
 apply hEk.Card.hEj.abi (v.aCv q a hj hd hr π hm)
 apply mul_le_mul_of_nonneg_left _ (gcn _)
 exact(div_le_div_of_nonneg_right (by linarith only[v.pos,hg]:e.G≤2*x) θ_pos.le).trans
  (rQq (v.pos.le.trans hg))
theorem high(q:baC P F d)(a:Flow.pud P F Q U D)(hn:Q∉P)
  (hb:2≤bbi F∨4≤bbh F):
  aAy.kRC.m8A p.ag9.law e:=by
 intro x hg
 have hp:=gbA (v.pos.trans_le hg)
 apply v.screen _ (fun r _=>hp r)
 intro J hj hd r hr π
 by_cases hm:Q∈J
 · have he:=q.proper v.parent.prime v.parent.size v.parent.dGM a.polar hn π.prime π.size
    (v.aCG J hj) hm (hHm π.prime π.size π.dGM true)
   have h₀:=π.hHo q.prime (v.aCG J hj q.mem) q.free a.polar.vertical
   have hh:2≤bbi F∨bbi F=1∧4≤bbh F:=by
    have:=a.polar.vertical
    omega
   have h₁:=(mul_le_mul_of_nonneg_right (hHm π.prime π.size π.dGM true) hr.2.1.le).trans
    ((v.count _ hj hd _ hr).trans hg)
   exact hEk.hHP (h₀ _ (he.aNd (by exact_mod_cast hh) hr.2.1 h₁
    ((q.rQj v.parent.size).ge.trans (v.degree.trans hg))))
    (mul_pos (val_pos (by decide)) (hp r)) (by linarith only[v.base])
 apply hEk.Card.hEj.abi (v.aCv q a hj hd hr π hm)
 apply mul_le_mul_of_nonneg_left _ (gcn _)
 apply(div_le_iff₀ θ_pos).mpr
 exact hg.trans (gby (v.pos.le.trans hg) r)
theorem rQl(q:baC P F d)(hy:bbi F=0)(he:1≤e.G):
  aAy.kRC.m8A p.ag9.law e:=by
 have hx:=(q.hJt v.parent.size).trans v.degree
 rw[Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at hx
 have h₁:(bbh F:ℚ)≤e.G/θ:=(le_div_iff₀ θ_pos).mpr (by rwa[mul_comm])
 have h₂:1≤e.G/θ:=(le_div_iff₀ θ_pos).mpr (by unfold θ;linarith only[he])
 intro x hg
 have hp:=gbA (v.pos.trans_le hg)
 apply v.screen _ (fun r _=>hp r)
 intro J hj hd r hr π
 have hn:=m6J π.prime π.size π.dGM q.prime (v.aCG J hj q.mem) q.free hy
 apply hEk.hHP _ (mul_pos (val_pos (by decide)) (hp r)) (by linarith only[v.base])
 apply(π.scalar h₂ (hn.trans (h₁.trans (le_add_of_nonneg_right zero_le_one)))).mono
 apply mul_le_mul_of_nonneg_left _ (gcn _)
 apply(div_le_iff₀ θ_pos).mpr
 exact hg.trans (gby (v.pos.le.trans hg) r)
end hGj
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Dual
variable{w:Span}{a:Bounds}{p:af2}{e:Entry}{v:ℕ}
theorem charge.sound
  (h:r5z p w e a (p.ga8 w a (v%16) (v/16)).q)
  (c:Component p w e):
  gil.gii (charge p w a v) (fun _=>0) e e.G:=by
 let f:=p.ga8 w a (v%16) (v/16)
 have cov:f.Covers e:=h.covers c
 have hg:val (ratio p a.G a.g f.q)*e.N≤e.G:=
  maximum c.points h.base ((c.share h.aDc _).trans h.degree)
 have hf:val f.front≤e.H:=by
  change val (if a.mode=0 then 0 else a.H)≤e.H
  split
  · exact val_zero.le.trans c.height
  exact h.height
 have hq:val (a.G/2)≤e.J:=
  (m63 _).trans ((div_le_div_of_nonneg_right h.degree (by norm_num)).trans c.abu)
 refine gil.m62 (hHS (cov.gx6 c.pay) hg h.degree) ?_
 rintro (_|_|_|_|_|i)
 · change val f.jet+val 0*e.N≤e.g
   rw[val_zero,zero_mul,add_zero]
   exact cov.jet
 · change val f.front+val 0*e.N≤e.h
   rw[val_zero,zero_mul,add_zero]
   exact cov.height
 · change val f.front+val 0*e.N≤e.H
   rw[val_zero,zero_mul,add_zero]
   exact hf
 · change val (a.G/2)+val 0*e.N≤e.J
   rw[val_zero,zero_mul,add_zero]
   exact hq
 · change val a.G+val 0*e.N≤e.G
   rw[val_zero,zero_mul,add_zero]
   exact h.degree
 change val 0+val 0*e.N≤e.J
 rw[val_zero,zero_mul,add_zero]
 exact c.other
theorem charge.hEN(h:gaX p a e)(hs:a.ready)(hw:w.gaT e)
  (hc:0<p.tax.C)(hp:p.gaW e (fun _=>0))(hq:0≤e.Q)
  (c:Component p w e)(ok:allowed p w a v=true):
  gil.gii (charge p w a v) (fun _=>0) e e.G:=by
 have u:cfr p a w.r (v%16) (v/16):=by unfold cfr;exact of_decide_eq_true ok
 refine charge.sound ⟨?_,h.limit,h.degree,h.height,h.other,h.base,h.front,h.reverse,
  h.jet hs hw,h.gbk hs hw⟩ c
 by_cases hz:a.z=0
 · simp only[af2.ga8,if_pos hz]
   exact hp.local (w:=w) hc c.points hq hw.left (fun _=>val_zero.le)
 exact(h.aKV hz).pay hs.1 hs.2.1 hc c.points hq hw.left u
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Dual
def interval(mode:ℕ)(t:ℚ):Prop:=
 (mode=1→t≤val cut∨val hLi≤t)∧(mode=2→val cut<t)
structure nVk(B mode j:ℕ) (m:avX) (e:Entry):Prop where
 floor:val (age B j)≤e.t
 back:(flags B j).testBit 1=true→ ∀i≤m.n,e.t≤val (m.tick i)→e.J≤val (m.row i).J
 front:(flags B j).testBit 2=true→ ∀i≤m.n,e.t≤val (m.tick i)→e.H≤val (m.row i).J
 time:eligible j=true→interval mode e.t
variable{B mode i j x y a k:ℕ}{m:avX}{e:Entry}
theorem dQH.vfX(h:dQH B j x y a k e.t)
  (hb:16000000≤28896*a→ ∀i≤m.n,e.t≤val (m.tick i)→e.J≤val (m.row i).J)
  (hf:afq B x y k→ ∀i≤m.n,e.t≤val (m.tick i)→e.H≤val (m.row i).J)
  (ht:5≤x→1≤y→interval mode e.t):nVk B mode j m e:=by
 refine⟨?_,fun q=>hb (h.back q),fun q=>hf (h.front q),fun q=>
  ht (h.matchAxis q).1 (h.matchAxis q).2⟩
 simpa only[val,rat,unit,Nat.cast_ofNat] using h.time
variable[bpB]
theorem nVk.up(h:nVk bpB.b mode j m e)(hd:lzr i j=true):
  nVk bpB.b mode i m e:=by
 simp only[lzr,Bool.and_eq_true,decide_eq_true_eq] at hd
 obtain⟨⟨⟨⟨he,_⟩,h₁⟩,h₂⟩,h₃⟩:=hd
 have hs:vfZ (flags bpB.b i) (flags bpB.b j)=true:=by
  rcases bpB.bhC with q|q|q
  · rw[q];exact h₁
  · rw[q];exact h₂
  · rw[q];exact h₃
 obtain⟨ha,hb,hc,_⟩:=of_decide_eq_true hs
 exact⟨(val_le.mpr ha).trans h.floor,h.back ∘ hb,h.front ∘ hc,h.time ∘ he⟩
theorem nVk.parent(h:nVk bpB.b mode j m e)
  (p:Path (aay bpB.b) j i)(hi:i<9972):
  nVk bpB.b mode i m e:=by
 have good (i:ℕ) (hi:i<9972):=pmV.out (hJ9.mp vfY i hi)
 induction p with
 | leaf=>exact h
 | left hn _ ih=>
   have s:=((good _ hi).2 hn).1.out
   exact(ih s.1).up s.2.1
 | right hn _ ih=>
   have s:=((good _ hi).2 hn).2.out
   exact(ih s.1).up s.2.1
theorem nVk.possible{p:Part}(h:nVk B mode p.tag m e)
  (u:gaX m.law (aay B p.tag) e)(hw:(m.aEe p).gaT e)
  (hj:p.j≤m.n):rQH B mode p.tag (m.aEe p)=true:=by
 have end':=hw.right
 have low:=val_le.mp (h.floor.trans end')
 simp only[rQH,Bool.and_eq_true,decide_eq_true_eq]
 refine⟨u.possible hw,low,fun q=>val_le.mp (u.other.trans (h.back q _ hj end')),
  fun q=>val_le.mp (u.height.trans (h.front q _ hj end')),?_⟩
 intro q
 constructor
 · intro he
   rcases (h.time q).1 he with ht|ht
   · exact .inl ⟨val_le.mp (hw.left.trans ht),val_le.mp (h.floor.trans ht)⟩
   exact .inr (val_le.mp (ht.trans end'))
 exact fun he=>lt_of_not_ge fun hc=>(not_le.mpr ((h.time q).2 he)) (end'.trans (val_le.mpr hc))
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Dual
variable[bpB]
variable{m:avX}{e:Entry}{s:Script}{p:Part}
variable{tab:f8P}{mode j i v fuel:ℕ}{sc:gil.Score}
def vgD(B j i:ℕ):=Path (aay B) j i∧i<9972
theorem vgD.next(h:vgD bpB.b j i)(hl:left i≠0):
  vgD bpB.b j (left i)∨vgD bpB.b j (right i):=by
 have hc:=(pmV.out (hJ9.mp vfY i h.2)).2 hl
 exact(h.1.split hl).imp (fun p=>⟨p,hc.1.1⟩) (fun p=>⟨p,hc.2.1⟩)
def Within(B:ℕ)(m:avX)(e:Entry)(j:ℕ)(p:Part):Prop:=
 p.aMy m 4 (vgD B j) e
private theorem vgF{d:ℕ}(h:Within bpB.b m e j p)
  (hd:p.i≤d∧d≤p.j):
  Within bpB.b m e j {p with j:=d}∨Within bpB.b m e j {p with i:=d}:=by
 rcases le_total e.t (value (m.tick d)) with u|u
 · exact .inl ⟨hd.1,hd.2.trans h.stop,h.before,u,h.path,h.aN9,h.far⟩
 exact .inr ⟨hd.2,h.stop,u,h.after,h.path,h.aN9,h.far⟩
theorem Within.branch{t d:ℕ}(h:Within bpB.b m e j p)
  (ok:s9C p t d=true):
  Within bpB.b m e j (move p t d false)∨Within bpB.b m e j (move p t d true):=by
 unfold move
 by_cases hh:t=2
 · simp only[if_pos hh,Bool.false_eq_true,if_false,if_true]
   simp only[s9C,if_pos hh,decide_eq_true_eq] at ok
   rcases vgD.next h.path ok with u|u
   · exact .inl ⟨h.order,h.stop,h.before,h.after,u,h.aN9,h.far⟩
   exact .inr ⟨h.order,h.stop,h.before,h.after,u,h.aN9,h.far⟩
 simp only[if_neg hh,Bool.false_eq_true,if_false,if_true]
 refine vgF h ?_
 by_cases ht:t=1
 · rw[if_pos ht]
   have:=h.order
   omega
 rw[if_neg ht]
 simpa only[s9C,if_neg hh,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,ht,false_or] using ok
structure nFU(tab:f8P) (B mode j:ℕ) (e:Entry):Prop where
 obs:f8O tab e
 cap:0<tab.ag9.law.tax.C
 alZ:gaX tab.ag9.law (aay B j) e
 alert:nVk B mode j tab.ag9 e
theorem nFU.vgE(h:nFU tab bpB.b mode j e)(hp:Within bpB.b tab.ag9 e j p)
  (ok:leaf bpB.b mode tab.ag9 sc p v=true):gil.gij sc e e.G:=by
 have path:=show vgD bpB.b j p.tag from hp.path
 obtain⟨hr,hc,_⟩:=child path.1 path.2
 have aKV:=h.alZ.parent h.obs.count hc
 have a:=h.alert.parent path.1 path.2
 have ready:=h.obs.aEe hp
 have reaches':=a.possible aKV ready hp.stop
 simp only[leaf,reaches',Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ok
 exact⟨_,_,charge.hEN aKV hr ready h.cap h.obs.plain h.obs.aDc (h.obs.component hp) ok.1,ok.2⟩
theorem nFU.sound(h:nFU tab bpB.b mode j e)(hp:Within bpB.b tab.ag9 e j p)
  (ok:run bpB.b mode tab.ag9 sc s fuel p i=true):gil.gij sc e e.G:=by
 induction fuel generalizing p i with
 | zero=>contradiction
 | succ n ih=>
   rw[run] at ok
   split at ok
   · exact h.vgE hp ok
   simp only[Bool.and_eq_true] at ok
   rcases hp.branch ok.1.1 with v|v
   · exact ih v ok.1.2
   exact ih v ok.2
theorem vgz(h:f8O tab e)(hp:0<tab.ag9.law.tax.C)
  (h₀:val (tab.ag9.tick 0)≤e.t)(hn:e.t≤val (tab.ag9.tick tab.ag9.n))
  (gb4:Path (aay bpB.b) j (nVC s.kind))
  (u:gaX tab.ag9.law (aay bpB.b j) e)
  (alert:nVk bpB.b mode j tab.ag9 e)
  (hc:fits bpB.b mode tab.ag9 sc s fuel=true):
  gil.gij sc e e.G:=by
 simp only[fits,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨_,_,hs⟩,hr⟩:=hc
 have hh:nFU tab bpB.b mode j e:=⟨h,hp,u,alert⟩
 refine hh.sound (s:=s) (i:=0) (p:=tab.ag9.hHU s) (fuel:=fuel) ⟨Nat.zero_le _,le_rfl,h₀,hn,?_,fun h=>by omega,fun h=>by omega⟩ hr
 change vgD bpB.b j s.first
 rw[hs]
 refine⟨gb4,?_⟩
 simp only[nVC,Bool.cond_eq_ite]
 split_ifs<;>decide
end ahk.Certificate.a9e.a9c.aAy.fE4
end
end
section
/-! Integer k=12 bids. Clock cut and offset are inherited from NearClock20.
    The half-degree and both linear credits use the same Plane cost. -/
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.aAy.kRC
open ahk.Dual
def aEg(b:ℕ)(p:af2):Prop:=
 p.tax.high*b≤10324932538∧142138≤p.tax.L₂
instance (b:ℕ) (p:af2):Decidable (aEg b p):=by unfold aEg;infer_instance
def t79(d:ℕ):=
 if d≤50*unit then min (ga2 d)
  (max (gch 3720000000 d) (gch 1210000000 (gch d d)+2*unit))
 else ga2 d
def t8a(d:ℕ):=38*unit≤d∧d≤45*unit
instance (d:ℕ):Decidable (t8a d):=by unfold t8a;infer_instance
def t78(d:ℕ):=
 if t8a d then min (t79 d)
  (max (gch 3720000000 d) (gch 1196000000 (gch d d)+2*unit))
 else t79 d
def cost(p:af2)(d:ℕ):=
 «over» (p.tax.high*gb1 (p.tax.L₂*d)) (t78 d)
def m8w(p:af2)(w:Span)(d:ℕ):=
 hEQ.project p (hEQ.hEc w) (af2.gbw d (hEQ.hEc w)) w.H
def ticket(p:af2)(w:Span)(l d:ℕ):=
 p.direct w 12 l (cost p d) w.H (265*unit) (m8w p w d)
def bid(p:af2)(w:Span)(l d:ℕ):Quote×(ℕ→ℕ):=
 let a:=ticket p w l d
 ({hHR.extend (a.quote p.hi) a.g l with one:=gil.m6Z l},gil.m61 10 (cost p d))
def hO8(p:af2):gil.gik where
 afq w:=min w.G (2*w.H)
 quote w l d _ _:=bid p w l d
def initial(m:avX)(lo:ℕ):Part:=⟨0,m.n,lo,2*(m.row m.n).C,0⟩
def kRH(m:avX)(sc:gil.Score)(s:Script)(lo:ℕ):Bool:=
 (hO8 m.law).run m sc s 30 (initial m lo) 0
def fits(m:avX)(sc:gil.Score)(s:Script):Bool:=
 kRH m sc s (2*unit)
def kSb(m:avX)(sc:gil.Score)(s:Script):Prop:=
 s.kind=12∧fits m sc s=true
instance (m:avX) (sc:gil.Score) (s:Script):Decidable (kSb m sc s):=by
 unfold kSb;infer_instance
noncomputable section
structure Profile(p:af2) (e:Entry):Prop where
 cost:∀d:ℕ,e.G≤val d→e.G/2+val (kRC.cost p d)*e.N≤e.H
variable{p:af2}{w:Span}{e:Entry}{m:avX}{l d:ℕ}
theorem charge(h:gil.f8O m e)(hj:m8A m.law e)
  (ha:val w.start≤e.t)(hh:e.H≤val w.H)(hd:e.G≤val d):
  val (m8w m.law w d)*e.N≤e.Q:=by
 have hc:0<w.H:=by
  by_contra! hc
  have ht:=h.positive.trans_le hh
  rw[Nat.eq_zero_of_le_zero hc,val_zero] at ht
  exact lt_irrefl _ ht
 have hx:0<val d:=lt_of_lt_of_le (by linarith only[h.degree]) hd
 exact(hj _ hd).aav h.tax h.count h.aDc ha hc hh
  (fun _=>⟨gbA hx _,gbx d _⟩)
def Corners(m:avX)(e:Entry):Prop:=
 ∀i≤ m.n,e.t≤val (m.tick i) →
  e.G≤val (m.row i).G∧e.H≤val (m.row i).H∧e.H≤val (m.row i).C
theorem gUz{b:f8P}(h:Section.idn b (Section.hEJ e .full)):Corners b.ag9 e:=by
 intro i hi ht
 obtain⟨hg,hh,_,_,_,hc,_⟩:=h i hi ht
 exact⟨hg,hh,hc⟩
theorem valid(h:gil.f8O m e)(hp:Profile m.law e)
  (ho:Corners m e)(hj:m8A m.law e):
  (hO8 m.law).Valid m (Section.hEJ e .full) e.G:=by
 have H (a:Part) (ha:gil.gik.gaT m a (Section.hEJ e .full)):
   e.G≤val (m.aEe a).G∧e.H≤val (m.aEe a).H:=by
  have hh:=ho _ ha.stop ha.after
  exact⟨hh.1,hh.2.1⟩
 have U (a:Part) (ha:gil.gik.gaT m a (Section.hEJ e .full)):
   e.G≤val ((hO8 m.law).afq (m.aEe a)):=by
  obtain⟨hg,hh⟩:=H a ha
  change e.G≤val (min _ (2*_))
  rw[val_min,gcp,Nat.cast_ofNat]
  exact le_min hg (by linarith only[h.low,hh])
 refine⟨U,?_⟩
 intro a ha v y _
 let w:=m.aEe a
 let d:=(hO8 m.law).top m a
 have hd:e.G≤val d:=by
  unfold d gil.gik.top
  rw[val_min]
  exact le_min ha.far (U a ha)
 obtain⟨hg,hh⟩:=H a ha
 have f:Curve m.law w (Section.hEJ e .full) 12 a.lo (cost m.law d) w.H (265*unit)
   (m8w m.law w d):=by
  refine⟨charge (e:=e) (w:=w) (d:=d) h hj ha.before hh hd,ha.aN9,hh,?_,hp.cost _ hd,fun _=>⟨rfl,hg⟩,fun _=>⟨rfl,hh⟩⟩
  rw[gcq];norm_num;exact h.af6
 have c:Component m.law w (Section.hEJ e .full):=
  ⟨h.count,h.af6,ha.after,h.pay,h.control,by change 0≤e.G;linarith only[h.degree],
   h.positive.le,by change 0≤e.J;linarith only[h.degree,h.abu],h.abu⟩
 exact gil.m6Y f c (by decide)
theorem nkm{sc:gil.Score}{s:Script}
  (h:gil.f8O m e)(hp:Profile m.law e)(ho:Corners m e)
  (hj:m8A m.law e)(hl:val l≤e.G)(hc:kRH m sc s l=true):
  gil.gij sc (Section.hEJ e .full) e.G:=by
 apply(valid h hp ho hj).sound _ hc
 refine⟨Nat.zero_le _,le_rfl,h.start,h.stop,hl,?_⟩
 change e.G≤val (2*(m.row m.n).C)
 rw[gcp];norm_num
 linarith only[h.low,(ho _ le_rfl h.stop).2.2]
theorem kRt{sc:gil.Score}{s:Script}{b:f8P}
  (h:gil.f8O b.ag9 e)(hp:Profile b.ag9.law e)
  (hc:Section.idn b (Section.hEJ e .full))(hj:m8A b.ag9.law e)
  (hd:2≤e.G)(hw:kSb b.ag9 sc s):
  gil.gij sc (Section.hEJ e .full) e.G:=
 nkm h hp (gUz hc) hj (by rw[gcq];norm_num;exact hd) hw.2
end
end ahk.Certificate.a9e.a9c.aAy.kRC
end
section
set_option backward.isDefEq.respectTransparency false
section
/-! The scalar branch needs no interpolation test and does not use the rank estimate. -/
noncomputable section
namespace ahk.Shift
open scoped Classical
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C J:Ideal R}{H P:R}{m n δ A B Q:ℚ}{G:a5j}{s:K}
  {Γ t:Finset K}{h:ℕ}{Φ:Phase}{L:List (Ideal R)}
def base(C:Ideal R):=Plane.a θ*gdg C+gc6.c θ*geG C
theorem gda.scalar(a:gda C H P m n G s Γ t h Φ L)(hy:bbi H=0)
  (hJ:J∈L):
  due G s Γ J≤ m*mixed J [gdh]+(1/8)*mixed J [frame 1 1]:=by
 obtain⟨hp,hl,hq,hd⟩:=a.div.has J hJ
 have hu:=gdM (I:=J) (gdW gdi) hd.le
 rcases a.agv hJ with he | ⟨hs,hu'⟩
 · exact he.trans (le_add_of_nonneg_left (mul_nonneg (by linarith only[a.law.min]) hu))
 have h₁:(hEw h:ℚ)*bbh H≤16000000:=by
  have hj:(hEw h:ℚ)≤15488:=by
   exact_mod_cast (show hEw h≤15488 by unfold hEw;split_ifs<;>decide)
  linarith only[mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (bbh H)),a.law.width,a.maxM]
 have hh:=a.law.branch.swI a.law.prime a.law.seed hy hl hp hd hs hu'
  (a.law.small hp hd hl hq) (gic G s Γ J) a.aqR a.arY ((gie ..).trans a.sub)
  h₁ a.law.width
 rw[t7T] at hh
 unfold due
 linarith only[hh,ggN hd.le,hu.trans (m7O hd.le)]
theorem gda.gdv(a:gda C H P m n G s Γ t h Φ L)(hy:bbi H=0)
  (ha:2*m*(n+1)+(2*m+1)/4≤4*Plane.a θ*Q)
  (hb:1/8≤gc6.c θ*Q):
  (L.map (due G s Γ)).sum≤Q*base C:=by
 let f (J:Ideal R):=m*mixed J [gdh]+(1/8)*mixed J [frame 1 1]
 have ht:=ggQ (L:=L) (p:=1) (c:=f) (f:=due G s Γ)
  (fun _ hj=>by rw[one_mul];exact a.scalar hy hj)
 rw[one_mul] at ht
 apply ht.trans
 unfold f
 rw[dXb]
 have hm:0≤ m:=by linarith only[a.law.min]
 refine(add_le_add (mul_le_mul_of_nonneg_left (tTP a.law a.div) hm)
  (mul_le_mul_of_nonneg_left
   ((t7L a.law a.full a.div).trans (t7J a.law a.full a.law.width))
   (by norm_num:(0:ℚ)≤1/8))).trans ?_
 have hL:2*m+(m+1)/4≤4*Plane.a θ*Q:=by
  linarith only[ha,hm,mul_nonneg hm (a.law.lower.trans a.law.value)]
 have hs:gdg C=2*bbf H+gdl C H:=by unfold gdl;ring
 unfold t8b t81 base
 rw[hy,Nat.cast_zero,hs]
 linarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (bbf H)),
  mul_le_mul_of_nonneg_right hL (gdm a.law a.full),
  mul_le_mul_of_nonneg_right hb (gdn a.law)]
theorem gda.balance(a:gda C H P m n G s Γ t h Φ L)
  (hchecks:dZu m n (4*Plane.a θ*Q) (gc6.c θ*Q)):
  residual C H m n (4*Plane.a θ*Q)≤Q*base C:=by
 unfold residual base
 rw[a5h]
 have hs:gdg C=2*bbf H+gdl C H:=by unfold gdl;ring
 rw[hs]
 linarith only[mul_le_mul_of_nonneg_right hchecks.axis (gdm a.law a.full),
  mul_le_mul_of_nonneg_right hchecks.jet (gdn a.law)]
theorem gda.cover(a:gda C H P m n G s Γ t h Φ L)
  (hz:On G s C Γ):
  10/89*(Γ.card:ℚ) ≤
   (L.map (due G s Γ)).sum+10/89*mixed C [j4Q Ω P,S]:=by
 have hd:=a.div.ptj [S] _ (gdW geD) rfl (m6V P)
  (Submodule.subset_span (by simp))
 have hh:=ggx a.div a.law.prime a.law.size a.law.cut.proper hz
  (fun z hz'=>a.law.cut.zeros _ _ _ (hz z hz' _ a.law.branch.mem))
  (by norm_num:(0:ℚ)≤10/89)
  (agx:=fun J=>1*due G s Γ J+10/89*gdJ J) (by
   intro J _ Γ' hsub h'
   have h₁:(Γ'.card:ℚ)≤(sxz G s Γ J).card:=
    Nat.cast_le.mpr (Finset.card_le_card (fun z h=>Finset.mem_filter.mpr ⟨hsub h,h' z h⟩))
   unfold due;linarith only[h₁])
 rw[dXb,one_mul] at hh
 exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num)))
end ahk.Shift
end
end
section
/-! Apply the finite test, including the zero-width edge. -/
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{H P:R}{m n g x y:ℚ}{G:a5j}{s:K}
 {Γ t:Finset K}{h M N:ℕ}{Φ:Phase}{L:List (Ideal R)}
theorem t5L(g:ℚ):0<aas g:=by
 refine lt_of_lt_of_le ?_ (le_max_right _ _)
 positivity
theorem t5K(hx:0≤x)(hy:x≤y):aas x≤aas y:=
 max_le_max (mul_le_mul_of_nonneg_left hy (by norm_num))
  (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy _) (by norm_num)) le_rfl)
theorem t5M(U:Uniform)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hn:1≤n)(hm:n≤ m)(hg:Plane.fee θ m n≤50)(hh:h≤5588):
  t5J h (M-1) (2*N-1)∧dZu m n (4*Plane.a θ*aas (Plane.fee θ m n))
   (gc6.c θ*aas (Plane.fee θ m n)):=by
 have h₀:1≤N:=by exact_mod_cast hn.trans_eq hN.symm
 have h₁:2*N≤M:=by exact_mod_cast (show 2*(N:ℚ)≤M by linarith only[hm,hM,hN])
 have h₂:28896*M+118256*N≤8802400:=by
  norm_num[Plane.fee,θ] at hg
  exact_mod_cast (show 28896*(M:ℚ)+118256*N≤8802400 by linarith only[hg,hM,hN])
 obtain⟨he,hc⟩:=U M N h₀ h₁ h₂
 rw[show(M:ℚ)/2=m by linarith only[hM],hN] at hc
 refine⟨?_,hc⟩
 unfold t5J at he ⊢
 exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
  (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _)) _) _)) he
theorem t5N(hg:θ≤g):10/89≤gc6.c θ*aas g:=by
 have h₀:372/10*g≤aas g:=le_max_left _ _
 norm_num[gc6.c,θ] at hg ⊢
 linarith only[hg,h₀]
theorem t5O(a:gda C H P m 0 G s Γ t h Φ L):
  (L.map (due G s Γ)).sum≤aas (Plane.fee θ m 0)*base C:=by
 have he:bbi H=0:=Nat.eq_zero_of_le_zero (by exact_mod_cast a.law.height)
 have h₀:372/10*Plane.fee θ m 0≤aas (Plane.fee θ m 0):=le_max_left _ _
 apply a.gdv he
 · norm_num[Plane.a,θ]
   unfold Plane.fee at *
   norm_num[θ] at h₀ ⊢
   linarith only[h₀,a.law.min]
 norm_num[gc6.c,θ]
 unfold Plane.fee at *
 norm_num[θ] at h₀ ⊢
 linarith only[h₀,a.law.min]
theorem Uniform.bound(U:Uniform)(a:gda C H P m n G s Γ t h Φ L)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)(hg:Plane.fee θ m n≤50):
  (L.map (due G s Γ)).sum≤aas (Plane.fee θ m n)*base C:=by
 by_cases he:N=0
 · rw[he,Nat.cast_zero] at hN
   subst n
   exact t5O a
 have hn:1≤n:=(show(1:ℚ)≤N by exact_mod_cast (show 1≤N by omega)).trans_eq hN
 obtain⟨heps,hc⟩:=t5M U hM hN hn a.law.order hg a.arY.high
 rcases (Nat.eq_zero_or_pos (bbi H)) with hy|hy
 · exact a.gdv hy hc.scalar (le_trans (by linarith only[hn]) hc.jet)
 have hh:((2*N:ℕ):ℚ)=2*n:=by rw[Nat.cast_mul,Nat.cast_ofNat,hN]
 exact(a.mQC hy hM hh heps hc).trans (a.balance hc)
theorem Uniform.charge(U:Uniform)(b:gc5 C H P m n)(hc:gc9 C)
  (hz:On G s C Γ)(pk:gc8 G s t h)(ht:gdb Φ h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)(hfee:Plane.fee θ m n≤g)(hg:g≤50)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y):
  10/89*(Γ.card:ℚ)≤aas g*base C +
   10/89*(x*mixed C [gdh,S]+((y+1)/2)*mixed C [frame 2 2,S]):=by
 have hn:=b.lower.trans b.value
 have hl:=hfee.trans hg
 have hm:m≤153:=by
  norm_num[Plane.fee,θ] at hl
  linarith only[hn,hl]
 have hn':=(Dual.slope.gdq b.order).trans hl
 have hf:0≤base C:=by
  exact add_nonneg (mul_nonneg Dual.slope.ap.le (gdr b.size.le (gdo ..) gdi))
   (mul_nonneg (by unfold gc6.c;positivity) (gdn b))
 obtain⟨L,hL⟩:=gds b.prime b.cut.proper (show dim C=1+1 from b.size)
 have a:gda C H P m n G s Γ t h Φ L:=⟨b,hc,pk,ht,hΓ,hr,hm,hn',hL⟩
 exact(a.cover hz).trans (add_le_add
  ((U.bound a hM hN hl).trans (mul_le_mul_of_nonneg_right
   (t5K (hn.trans (Dual.slope.gdq b.order)) hfee) hf))
  (mul_le_mul_of_nonneg_left (b.cut.seed b.prime b.size b.seed hx hy) (by norm_num)))
end ahk.Shift
end
end
section
/-! Nonnegative mixed-area prices for all components of the graph cut. -/
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C Z₀:Ideal R}{H P:R}{m n g x y w:ℚ}{G:a5j}{s:K}
 {Γ t:Finset K}{h M N:ℕ}{Φ:Phase}{L:List (Ideal R)}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def t7X(x y w g:ℚ)(μ:Measure):ℚ:=
 aas g*((Plane.a θ-gc6.c θ)*μ B₂ gdh+gc6.c θ*μ B₂ B₂/2) +
  10/89*(x*μ gdh S+((y+1)/2)*μ B₂ S+w*μ B₂ S)
theorem t7Z(L:List (Ideal R)):
  (L.map (fun C=>t7X x y w g (area C))).sum =
   t7X x y w g (fun A B=>(L.map (fun C=>mixed C [A,B])).sum):=by
 induction L with
 | nil=>simp[t7X]
 | cons C L ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  unfold t7X area
  ring
theorem t7Y(h:Divisor Z₀ geN 2 L)(hp:Parent Z₀ false)
  (hx:0≤x)(hy:0≤y)(hw:0≤w):
  (L.map (fun C=>t7X x y w g (area C))).sum ≤
   aas g*gc6.jet θ (geK Z₀) (geL Z₀) +
    10/89*extra x y (geE Z₀) (geF Z₀) w:=by
 rw[t7Z]
 apply le_trans (b:=t7X x y w g (geH Z₀))
 · have ha:0≤Plane.a θ-gc6.c θ:=by norm_num[Plane.a,gc6.c,θ]
   have hc:0≤gc6.c θ:=by norm_num[gc6.c,θ]
   have he:=(t5L g).le
   unfold t7X
   gcongr<;>apply gbn h hp.size<;>first | exact gdi | exact geD | exact gdo ..
 unfold t7X gc6.jet geK geL extra geF geE
 rw[geJ hp.prime hp.size (geO hp.dGM) gdi,
  geJ hp.prime hp.size (geO hp.dGM) (gdo ..)]
 exact le_of_eq (by ring)
theorem t71(hd:dim C=2)(hw:0≤w):
  aas g*base C+10/89*(x*mixed C [gdh,S]+((y+1)/2)*mixed C [B₂,S]) ≤
   t7X x y w g (area C):=by
 unfold base geG gdg t7X area
 linarith only[mul_nonneg hw (gdr hd.le (gdo 2 2) geD)]
theorem t70(hd:dim C=2)(hx:0≤x)(hy:0≤y)(hw:0≤w)(hg:θ≤g):
  10/89*mixed C [B₂,B₁]+10/89*(w*mixed C [B₂,S])≤t7X x y w g (area C):=by
 have ht:2*mixed C [B₂,B₁]≤mixed C [B₂,B₂]:=by
  rw[geT hd.le (gdo ..) (gdo 1 1)]
  exact geM (Z₀:=C) (gdW (gdo 2 2)) hd.le
 have ha:0≤Plane.a θ-gc6.c θ:=by norm_num[Plane.a,gc6.c,θ]
 have hb:=mul_nonneg (mul_nonneg (t5L g).le ha)
  (gdr hd.le (gdo 2 2) gdi)
 have hc:=mul_le_mul_of_nonneg_right (t5N hg) (gdr hd.le (gdo 2 2) (gdo 2 2))
 unfold t7X area
 linarith only[ht,hb,hc,mul_nonneg hx (gdr hd.le gdi geD),
  mul_nonneg (show 0≤(y+1)/2 by positivity) (gdr hd.le (gdo 2 2) geD)]
end ahk.Shift
end
end
section
/-! Specialize the graph-paid argument of RibbonParents to the shifted polar bill. -/
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀:Ideal R}{F:R}{g:ℚ}{G:a5j}{s:K}
 {Γ t:Finset K}{h d:ℕ}{Φ:Phase}{e:Entry}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def t8C(Z₀:Ideal R)(F:R)(g:ℚ)(Γ:Finset K):=
 10/89*(Γ.card:ℚ) ≤
  aas g*gc6.jet θ (geK Z₀) (geL Z₀) +
  10/89*extra (bbh F) (bbi F) (geE Z₀) (geF Z₀) (ggp (geE Z₀))
theorem Uniform.graph(U:Uniform)(q:baC Z₀ F d)(hp:Parent Z₀ false)
  (hv:dim (ggH Z₀)=3)
  (hx:1≤bbh F)(ha:bbf F<Geo.bb9)(hb:1≤bbg F)
  (hg:a7k Z₀=g)(h₁:g≤50)(hj:ggq Z₀≤300000)
  (h₂:(bbh F:ℚ)*ggq Z₀≤570000000)(hp':ggn Z₀ F)
  (pk:gc8 G s t h)(ht:gdb Φ h)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ):
  t8C Z₀ F g Γ:=by
 obtain⟨L,hL⟩:=gds hp.prime (ggA hp.dGM) (show dim Z₀=2+1 from hp.size)
 have hfee:=(ggy hp.size).trans hg
 have hd:=ggu hp.size
 have h₀:=(Nat.cast_nonneg _).trans (ggs q)
 have h₃:a7k Z₀≤3400:=hg.le.trans (h₁.trans (by norm_num))
 have hw:0≤ggp (geE Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(ggr q hp.size h₃).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have hmin:θ≤g:=by
  rw[←hfee]
  have hh:=hx'.trans (ggw hp.size q)
  unfold Plane.fee
  norm_num[θ]
  linarith only[hh,h₀]
 obtain⟨M,hM⟩:=ggt hp.size
 have hN:((d*bbi F:ℕ):ℚ)=geF Z₀:=by rw[Nat.cast_mul,ggv q]
 apply le_trans _ (t7Y hL hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hw)
 apply ggx hL hp.prime hp.size (ggA hp.dGM) hz
  (fun z _=>ggG G s z) (by norm_num)
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=t70 hs (Nat.cast_nonneg (bbh F))
  (Nat.cast_nonneg (bbi F)) hw hmin
 by_cases hs':gdy C 3
 · have hb':=ggB hL hp.prime hp.size hp.dGM hC hs'
    le_rfl (show mixed Z₀ [B₂,S,T]≤2*geE Z₀ by unfold geE;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:gc9 C
   · have hu:=ggI q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,_⟩:=ggE q hp hl hb' h₃ ha hi hu
     exact(U.charge b hi h' pk ht (hsub.trans hΓ) hr' hM hN hfee.le h₁
      (Nat.cast_le.mpr hX) (Nat.cast_le.mpr hY)).trans (t71 hs hw)
   have hu:=ggJ hb' hp (ggF q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (by norm_num:(0:ℚ)≤10/89)).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num)
     (gdr hs.le (gdo ..) (gdo ..))))).trans hvac
 have hu:=ggC hp (ggF q hb) hc' hs hl he hs' h'
 exact((mul_le_mul_of_nonneg_left hu (by norm_num:(0:ℚ)≤10/89)).trans
  (le_add_of_nonneg_right (mul_nonneg (by norm_num)
   (mul_nonneg hw (gdr hs.le (gdo ..) geD))))).trans hvac
theorem t8C.aav(q:ggo Φ e Z₀ F d Γ)(aKV:t8C Z₀ F e.G Γ):
  10/89*e.N*aae.scale≤ inflate*aae.p*e.I*aas e.G:=by
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor (t5L e.G).le
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) (t5L _).le
 unfold t8C at aKV
 linarith only[ht,aKV,he,q.ajE]
end ahk.Shift
end
end
section
/-! Apply the finite test, including the zero-width edge. -/
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{H P:R}{m n g x y Q:ℚ}{G:a5j}{s:K}
 {Γ t:Finset K}{h M N:ℕ}{Φ:Phase}{L:List (Ideal R)}
theorem gdf(g:ℚ):0<gdd g:=by
 refine lt_of_lt_of_le ?_ (le_max_right _ _)
 positivity
theorem gde(hx:0≤x)(hy:x≤y):gdd x≤gdd y:=
 max_le_max (mul_le_mul_of_nonneg_left (max_le_max le_rfl hy) (by norm_num))
  (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
   ((by norm_num:(0:ℚ)≤38).trans (le_max_left _ _)) (max_le_max le_rfl hy) _)
   (by norm_num)) le_rfl)
theorem gdk(U:gdc)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hn:1≤n)(hm:n≤ m)(hg:Plane.fee θ m n≤45)(hh:h≤1144):
  let Q:=gdd (Plane.fee θ m n)
  let A:=4*Plane.a θ*Q
  gc3 m n A (gc6.c θ*Q) ∧
   (gdp m n m n≤A∨(gc4 h (M-1) (2*N-1)∧gc7 m n A)):=by
 have h₀:1≤N:=by exact_mod_cast hn.trans_eq hN.symm
 have h₁:2*N≤M:=by exact_mod_cast (show 2*(N:ℚ)≤M by linarith only[hm,hM,hN])
 have h₂:28896*M+118256*N≤7922160:=by
  norm_num[Plane.fee,θ] at hg
  exact_mod_cast (show 28896*(M:ℚ)+118256*N≤7922160 by linarith only[hg,hM,hN])
 have hcell:=U M N h₀ h₁ h₂
 unfold gc2 at hcell
 rw[show(M:ℚ)/2=m by linarith only[hM],hN] at hcell
 refine⟨hcell.1,hcell.2.imp id ?_⟩
 intro hnarrow
 refine⟨?_,hnarrow.2⟩
 have he:=hnarrow.1
 unfold gc4 at he ⊢
 exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
  (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _)) _) _)) he
theorem gdt(hg:θ≤g):10/89≤gc6.c θ*gdd g:=by
 have h₀:372/10*g≤gdd g:=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (le_max_left _ _)
 norm_num[gc6.c,θ] at hg ⊢
 linarith only[hg,h₀]
theorem gdw(a:gda C H P m 0 G s Γ t h Φ L):
  (L.map (due G s Γ)).sum≤gdd (Plane.fee θ m 0)*base C:=by
 have he:bbi H=0:=Nat.eq_zero_of_le_zero (by exact_mod_cast a.law.height)
 have h₀:372/10*Plane.fee θ m 0≤gdd (Plane.fee θ m 0):=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (le_max_left _ _)
 apply a.gdv he
 · norm_num[Plane.a,θ]
   unfold Plane.fee at *
   norm_num[θ] at h₀ ⊢
   linarith only[h₀,a.law.min]
 norm_num[gc6.c,θ]
 unfold Plane.fee at *
 norm_num[θ] at h₀ ⊢
 linarith only[h₀,a.law.min]
theorem gda.gdj(a:gda C H P m n G s Γ t h Φ L)
  (hchecks:gc3 m n (4*Plane.a θ*Q) (gc6.c θ*Q)):
  residual C H m n (4*Plane.a θ*Q)≤Q*base C:=by
 unfold residual base
 rw[a5h]
 have hs:gdg C=2*bbf H+gdl C H:=by unfold gdl;ring
 rw[hs]
 linarith only[mul_le_mul_of_nonneg_right hchecks.axis (gdm a.law a.full),
  mul_le_mul_of_nonneg_right hchecks.jet (gdn a.law)]
theorem gdc.bound(U:gdc)(a:gda C H P m n G s Γ t h Φ L)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)(hg:Plane.fee θ m n≤45)(hh₀:h≤1144):
  (L.map (due G s Γ)).sum≤gdd (Plane.fee θ m n)*base C:=by
 by_cases he:N=0
 · rw[he,Nat.cast_zero] at hN
   subst n
   exact gdw a
 have hn:1≤n:=(show(1:ℚ)≤N by exact_mod_cast (show 1≤N by omega)).trans_eq hN
 obtain⟨hc,hpay⟩:=gdk U hM hN hn a.law.order hg hh₀
 rcases (Nat.eq_zero_or_pos (bbi H)) with hy|hy
 · exact a.gdv hy hc.scalar (le_trans (by linarith only[hn]) hc.jet)
 have hh:((2*N:ℕ):ℚ)=2*n:=by rw[Nat.cast_mul,Nat.cast_ofNat,hN]
 exact(a.gdu hy hM hh hpay).trans (a.gdj hc)
theorem gdc.charge(U:gdc)(b:gc5 C H P m n)(hc:gc9 C)
  (hz:On G s C Γ)(pk:gc8 G s t h)(ht:gdb Φ h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)(hfee:Plane.fee θ m n≤g)(hg:g≤45)(hh:h≤1144)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y):
  10/89*(Γ.card:ℚ)≤gdd g*base C +
   10/89*(x*mixed C [gdh,S]+((y+1)/2)*mixed C [frame 2 2,S]):=by
 have hn:=b.lower.trans b.value
 have hl:=hfee.trans hg
 have hm:m≤153:=by
  norm_num[Plane.fee,θ] at hl
  linarith only[hn,hl]
 have hn':n≤50:=((Dual.slope.gdq b.order).trans hl).trans (by norm_num)
 have hf:0≤base C:=by
  exact add_nonneg (mul_nonneg Dual.slope.ap.le (gdr b.size.le (gdo ..) gdi))
   (mul_nonneg (by unfold gc6.c;positivity) (gdn b))
 obtain⟨L,hL⟩:=gds b.prime b.cut.proper (show dim C=1+1 from b.size)
 have a:gda C H P m n G s Γ t h Φ L:=⟨b,hc,pk,ht,hΓ,hr,hm,hn',hL⟩
 exact(a.cover hz).trans (add_le_add
  ((U.bound a hM hN hl hh).trans (mul_le_mul_of_nonneg_right
   (gde (hn.trans (Dual.slope.gdq b.order)) hfee) hf))
  (mul_le_mul_of_nonneg_left (b.cut.seed b.prime b.size b.seed hx hy) (by norm_num)))
end ahk.Shift
end
end
section
/-! Nonnegative mixed-area prices for all components of the graph cut. -/
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C Z₀:Ideal R}{H P:R}{m n g x y w:ℚ}{G:a5j}{s:K}
 {Γ t:Finset K}{h M N:ℕ}{Φ:Phase}{L:List (Ideal R)}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def geI(x y w g:ℚ)(μ:Measure):ℚ:=
 gdd g*((Plane.a θ-gc6.c θ)*μ B₂ gdh+gc6.c θ*μ B₂ B₂/2) +
  10/89*(x*μ gdh S+((y+1)/2)*μ B₂ S+w*μ B₂ S)
theorem geQ(L:List (Ideal R)):
  (L.map (fun C=>geI x y w g (area C))).sum =
   geI x y w g (fun A B=>(L.map (fun C=>mixed C [A,B])).sum):=by
 induction L with
 | nil=>simp[geI]
 | cons C L ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  unfold geI area
  ring
theorem geP(h:Divisor Z₀ geN 2 L)(hp:Parent Z₀ false)
  (hx:0≤x)(hy:0≤y)(hw:0≤w):
  (L.map (fun C=>geI x y w g (area C))).sum ≤
   gdd g*gc6.jet θ (geK Z₀) (geL Z₀) +
    10/89*extra x y (geE Z₀) (geF Z₀) w:=by
 rw[geQ]
 apply le_trans (b:=geI x y w g (geH Z₀))
 · have ha:0≤Plane.a θ-gc6.c θ:=by norm_num[Plane.a,gc6.c,θ]
   have hc:0≤gc6.c θ:=by norm_num[gc6.c,θ]
   have he:=(gdf g).le
   unfold geI
   gcongr<;>apply gbn h hp.size<;>first | exact gdi | exact geD | exact gdo ..
 unfold geI gc6.jet geK geL extra geF geE
 rw[geJ hp.prime hp.size (geO hp.dGM) gdi,
  geJ hp.prime hp.size (geO hp.dGM) (gdo ..)]
 exact le_of_eq (by ring)
theorem geS(hd:dim C=2)(hw:0≤w):
  gdd g*base C+10/89*(x*mixed C [gdh,S]+((y+1)/2)*mixed C [B₂,S]) ≤
   geI x y w g (area C):=by
 unfold base geG gdg geI area
 linarith only[mul_nonneg hw (gdr hd.le (gdo 2 2) geD)]
theorem geR(hd:dim C=2)(hx:0≤x)(hy:0≤y)(hw:0≤w)(hg:θ≤g):
  10/89*mixed C [B₂,B₁]+10/89*(w*mixed C [B₂,S])≤geI x y w g (area C):=by
 have ht:2*mixed C [B₂,B₁]≤mixed C [B₂,B₂]:=by
  rw[geT hd.le (gdo ..) (gdo 1 1)]
  exact geM (Z₀:=C) (gdW (gdo 2 2)) hd.le
 have ha:0≤Plane.a θ-gc6.c θ:=by norm_num[Plane.a,gc6.c,θ]
 have hb:=mul_nonneg (mul_nonneg (gdf g).le ha)
  (gdr hd.le (gdo 2 2) gdi)
 have hc:=mul_le_mul_of_nonneg_right (gdt hg) (gdr hd.le (gdo 2 2) (gdo 2 2))
 unfold geI area
 linarith only[ht,hb,hc,mul_nonneg hx (gdr hd.le gdi geD),
  mul_nonneg (show 0≤(y+1)/2 by positivity) (gdr hd.le (gdo 2 2) geD)]
end ahk.Shift
end
end
section
/-! Specialize the graph-paid argument of RibbonParents to the shifted polar bill. -/
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀:Ideal R}{F:R}{g:ℚ}{G:a5j}{s:K}
 {Γ t:Finset K}{h d:ℕ}{Φ:Phase}{e:Entry}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def ggm(Z₀:Ideal R)(F:R)(g:ℚ)(Γ:Finset K):=
 10/89*(Γ.card:ℚ) ≤
  gdd g*gc6.jet θ (geK Z₀) (geL Z₀) +
  10/89*extra (bbh F) (bbi F) (geE Z₀) (geF Z₀) (ggp (geE Z₀))
theorem gdc.graph(U:gdc)(q:baC Z₀ F d)(hp:Parent Z₀ false)
  (hv:dim (ggH Z₀)=3)
  (hx:1≤bbh F)(ha:bbf F<Geo.bb9)(hb:1≤bbg F)
  (hg:a7k Z₀=g)(h₁:g≤45)(hh:h≤1144)(hj:ggq Z₀≤300000)
  (h₂:(bbh F:ℚ)*ggq Z₀≤570000000)(hp':ggn Z₀ F)
  (pk:gc8 G s t h)(ht:gdb Φ h)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ):
  ggm Z₀ F g Γ:=by
 obtain⟨L,hL⟩:=gds hp.prime (ggA hp.dGM) (show dim Z₀=2+1 from hp.size)
 have hfee:=(ggy hp.size).trans hg
 have hd:=ggu hp.size
 have h₀:=(Nat.cast_nonneg _).trans (ggs q)
 have h₃:a7k Z₀≤3400:=hg.le.trans (h₁.trans (by norm_num))
 have hw:0≤ggp (geE Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(ggr q hp.size h₃).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have hmin:θ≤g:=by
  rw[←hfee]
  have hh:=hx'.trans (ggw hp.size q)
  unfold Plane.fee
  norm_num[θ]
  linarith only[hh,h₀]
 obtain⟨M,hM⟩:=ggt hp.size
 have hN:((d*bbi F:ℕ):ℚ)=geF Z₀:=by rw[Nat.cast_mul,ggv q]
 apply le_trans _ (geP hL hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hw)
 apply ggx hL hp.prime hp.size (ggA hp.dGM) hz
  (fun z _=>ggG G s z) (by norm_num)
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=geR hs (Nat.cast_nonneg (bbh F))
  (Nat.cast_nonneg (bbi F)) hw hmin
 by_cases hs':gdy C 3
 · have hb':=ggB hL hp.prime hp.size hp.dGM hC hs'
    le_rfl (show mixed Z₀ [B₂,S,T]≤2*geE Z₀ by unfold geE;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:gc9 C
   · have hu:=ggI q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,_⟩:=ggE q hp hl hb' h₃ ha hi hu
     exact(U.charge b hi h' pk ht (hsub.trans hΓ) hr' hM hN hfee.le h₁ hh
      (Nat.cast_le.mpr hX) (Nat.cast_le.mpr hY)).trans (geS hs hw)
   have hu:=ggJ hb' hp (ggF q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (by norm_num:(0:ℚ)≤10/89)).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num)
     (gdr hs.le (gdo ..) (gdo ..))))).trans hvac
 have hu:=ggC hp (ggF q hb) hc' hs hl he hs' h'
 exact((mul_le_mul_of_nonneg_left hu (by norm_num:(0:ℚ)≤10/89)).trans
  (le_add_of_nonneg_right (mul_nonneg (by norm_num)
   (mul_nonneg hw (gdr hs.le (gdo ..) geD))))).trans hvac
theorem ggm.aav(q:ggo Φ e Z₀ F d Γ)(aKV:ggm Z₀ F e.G Γ):
  10/89*e.N*aae.scale≤ inflate*aae.p*e.I*gdd e.G:=by
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor (gdf e.G).le
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) (gdf _).le
 unfold ggm at aKV
 linarith only[ht,aKV,he,q.ajE]
end ahk.Shift
end
end
section
noncomputable section
namespace ahk.Shift.gd6
open ahk.Dual
theorem dGp:block 1=true :=Kq
theorem dGq:block 2=true :=Kq
theorem dGr:block 3=true :=Kq
theorem dGs:block 4=true :=Kq
theorem dGt:block 5=true :=Kq
theorem dGN:block 6=true :=Kq
theorem t6V:block 7=true :=Kq
theorem t6W:block 8=true :=Kq
theorem t6X:block 9=true :=Kq
theorem t6k:block 10=true :=Kq
theorem rLk:block 11=true :=Kq
theorem rLo:block 12=true :=Kq
theorem rLp:block 13=true :=Kq
theorem t6l:block 14=true :=Kq
theorem t6m:block 15=true :=Kq
theorem t6n:block 16=true :=Kq
theorem t6o:block 17=true :=Kq
theorem t6p:block 18=true :=Kq
theorem t6q:block 19=true :=Kq
theorem t6r:block 20=true :=Kq
theorem t6s:block 21=true :=Kq
theorem rLq:block 22=true :=Kq
theorem t6t:block 23=true :=Kq
theorem t6u:block 24=true :=Kq
theorem t6v:block 25=true :=Kq
theorem t6w:block 26=true :=Kq
theorem t6x:block 27=true :=Kq
theorem t6y:block 28=true :=Kq
theorem t6z:block 29=true :=Kq
theorem t6A:block 30=true :=Kq
theorem t6B:block 31=true :=Kq
theorem t6C:block 32=true :=Kq
theorem t6D:block 33=true :=Kq
theorem t6E:block 34=true :=Kq
theorem t6F:block 35=true :=Kq
theorem t6G:block 36=true :=Kq
theorem t6H:block 37=true :=Kq
theorem t6I:block 38=true :=Kq
theorem t6J:block 39=true :=Kq
theorem t6K:block 40=true :=Kq
theorem t6L:block 41=true :=Kq
theorem t6M:block 42=true :=Kq
theorem t6N:block 43=true :=Kq
theorem t6O:block 44=true :=Kq
theorem t6P:block 45=true :=Kq
theorem t6Q:block 46=true :=Kq
theorem t6R:block 47=true :=Kq
theorem t6S:block 48=true :=Kq
theorem t6T:block 49=true :=Kq
theorem t6U:block 50=true :=Kq
end ahk.Shift.gd6
end
end
section
noncomputable section
namespace ahk.Shift.gd6
open ahk.Dual
variable{M n:ℕ}
def budget(M n:ℕ):=aas (Plane.fee θ (M/2) n)
def auT(M n:ℕ):=4*Plane.a θ*budget M n
theorem ddP(M n:ℕ):
  (abE M n:ℚ)=den*budget M n:=by
 have h:(G M n:ℚ)=2*88024*Plane.fee θ (M/2) n:=by
  unfold G Plane.fee θ
  push_cast
  ring
 unfold abE budget aas
 rw[Nat.cast_max,mul_max_of_nonneg _ _ (by positivity:(0:ℚ)≤ ↑den)]
 push_cast
 rw[h]
 unfold den
 push_cast
 rw[max_comm]
 congr 1<;>ring
theorem kcd(M n:ℕ):(cap M n:ℚ)≤1000*auT M n:=by
 have h:cap M n*(den*88024*88024)≤abE M n*2*28896*147152*1000:=
  Nat.div_mul_le_self _ _
 qify at h
 rw[ddP] at h
 unfold auT Plane.a θ
 unfold den at h
 push_cast at h
 linarith only[h]
theorem t7Q(hn:1≤n)
  (h:(2*n-1)*2*88024*88024*den≤28896*28896*abE M n):
  2*(n:ℚ)-1≤gc6.c θ*budget M n:=by
 have hw:1≤2*n:=by omega
 qify [hw] at h
 rw[ddP] at h
 unfold den at h
 push_cast at h
 unfold gc6.c θ
 linarith only[h]
theorem t7P(hn:1≤n)(hm:2*n≤M)(h:base M n (cap M n)=true)
  (r:gdp (M/2) n (M/2) n≤auT M n∨t7O (M/2) n (auT M n)):
  Cell M n:=by
 simp only[base,decide_eq_true_eq] at h
 obtain⟨hl,h₁,h₂,h₃⟩:=h
 refine⟨hl,?_,?_,t7Q hn h₃,r⟩
 · qify at h₁
   change 2*((M:ℚ)/2)*(n+1)+(2*((M:ℚ)/2)+1)/4≤auT M n
   linarith only[h₁,kcd M n]
 · have hw:1≤2*n:=by omega
   qify [hw,hm] at h₂
   change 2*(((n:ℚ)+1)*(2*((M:ℚ)/2)-2*n)+((M:ℚ)/2+1)*(2*n-1))≤auT M n
   linarith only[h₂,kcd M n]
end ahk.Shift.gd6
end
end
section
noncomputable section
namespace ahk.Shift.gd6
open ahk.Dual
variable{M n t:ℕ}
theorem tTF(hn:1≤n)(hm:2*n≤M)(h:f8l M n (cap M n)=true):
  t7O (M/2) n (auT M n):=by
 simp only[f8l,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨⟨⟨⟨hd,hg,hp,ht⟩,hb⟩,hr⟩,hs⟩,hf⟩,h₁⟩,h₂⟩:=h
 have B:=gh0 hb
 have R:=gh0 hr
 have S:=gh0 hs
 obtain⟨c₁,c₂,c₃⟩:=cover (by omega:n≤M) B R S hf
 simp only[Nat.cast_ofNat] at B R S
 have a₁:=ticket hn hm hg (kcd M n) (by decide:600≤941) h₁
 have a₂:=ticket hn hm hg (kcd M n) (by decide:540≤941) h₂
 simp only[Nat.cast_ofNat] at a₁ a₂
 refine⟨?_,?_,_,_,_,_,_,B,R,S,c₁,c₂,c₃,?_,a₁,a₂⟩
 · qify at hd
   linarith only[hd]
 · qify at hp
   rw[total hn hm] at hp
   linarith only[hp,kcd M n]
 · have hc:(↑(4*n*(M-n)+2*M:ℕ):ℚ)≤ ↑(4*upper M n:ℕ):=by exact_mod_cast ht
   rw[gh9 (by omega:n≤M),Nat.cast_mul] at hc
   norm_num only[Nat.cast_ofNat] at hc
   linarith only[hc]
theorem uas(hn:1≤n)(hm:2*n≤M)(h:check M n=true):Cell M n:=by
 simp only[check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 apply t7P hn hm h.1
 rcases h.2 with h|h
 · qify at h
   rw[total hn hm] at h
   exact .inl (by linarith only[h,kcd M n])
 exact .inr (tTF hn hm h)
theorem lookup(hm:2*n≤M)(hu:M<2*n+t)(h:aEe n t=true):
  check M n=true:=by
 induction t with
 | zero=>omega
 | succ t ih=>
  rw[aEe,Bool.and_eq_true] at h
  rcases eq_or_ne M (2*n+t) with h'|h'
  · exact h' ▸ h.1
  exact ih (by omega) h.2
theorem all(hn:1≤n)(hu:n≤50):block n=true:=by
 interval_cases n
 · exact dGp
 · exact dGq
 · exact dGr
 · exact dGs
 · exact dGt
 · exact dGN
 · exact t6V
 · exact t6W
 · exact t6X
 · exact t6k
 · exact rLk
 · exact rLo
 · exact rLp
 · exact t6l
 · exact t6m
 · exact t6n
 · exact t6o
 · exact t6p
 · exact t6q
 · exact t6r
 · exact t6s
 · exact rLq
 · exact t6t
 · exact t6u
 · exact t6v
 · exact t6w
 · exact t6x
 · exact t6y
 · exact t6z
 · exact t6A
 · exact t6B
 · exact t6C
 · exact t6D
 · exact t6E
 · exact t6F
 · exact t6G
 · exact t6H
 · exact t6I
 · exact t6J
 · exact t6K
 · exact t6L
 · exact t6M
 · exact t6N
 · exact t6O
 · exact t6P
 · exact t6Q
 · exact t6R
 · exact t6S
 · exact t6T
 · exact t6U
theorem uniform:Uniform:=by
 intro M n hn hm h
 have ht:n≤50:=by omega
 apply uas hn hm
 apply lookup hm _ (all hn ht)
 unfold limit
 omega
end ahk.Shift.gd6
end
end
section
/-! Calibration at a physical width b/88024 and exact rounding of the k=12 rate. -/
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.kRC
open ahk.Dual ahk.Shift ahk.aae
open Section.h5m
variable{p:af2}{r:Entry}{b d:ℕ}{ρ:ℚ}
theorem t83(d:ℕ)(hd:d≤50*unit):aas (val d)≤val (t79 d):=by
 rw[t79,if_pos hd,val_min]
 apply le_min
 · apply le_trans _ (ga3 _)
   unfold aas ga1
   apply max_le_max
   · norm_num[val,rat,unit]
   norm_num[val,rat,unit]
   linarith only[sq_nonneg (d:ℚ)]
 unfold aas
 rw[val_max,val_add,gcq,sq]
 rw[show(372/10:ℚ)=val 3720000000 by norm_num[val,rat,unit],
   show(121/10:ℚ)=val 1210000000 by norm_num[val,rat,unit]]
 exact max_le_max (gbE _ _) (add_le_add (timesUp₂ _ _ _) (by norm_num))
theorem t84(d:ℕ)(hd:38*unit≤d):
  gdd (val d)≤val
   (max (gch 3720000000 d) (gch 1196000000 (gch d d)+2*unit)):=by
 have ht:(38:ℚ)≤val d:=by
  simpa only[gcq,Nat.cast_ofNat] using (val_le.mpr hd)
 rw[gdd,max_eq_right ht,val_max,val_add,gcq,sq]
 rw[show(372/10:ℚ)=val 3720000000 by norm_num[val,rat,unit],
   show(1196/100:ℚ)=val 1196000000 by norm_num[val,rat,unit]]
 exact max_le_max (gbE _ _) (add_le_add (timesUp₂ _ _ _) (by norm_num))
theorem t85(hc:aEg b p):
  (p.tax.high:ℚ)*inflate*aae.p*(4*((b:ℚ)/88024))≤aae.scale:=by
 have h:(p.tax.high:ℚ)*b≤10324932538:=by exact_mod_cast hc.1
 norm_num[inflate,aae.p,aae.scale]
 linarith only[h]
theorem Profile.t86
  (hc:aEg b p)(hρ:ρ≤(b:ℚ)/88024)
  (hg:0≤r.G)(hh:r.G/2≤r.H)(hn:0≤r.N){I:ℚ}
  (hi:I≤4*ρ*(r.H-r.G/2))(hi':0≤I)
  (h₀:a5d (phase.L₂*r.G)*r.N*scale≤ inflate*aae.p*I*gc6.high θ r.G)
  (h₁:r.G≤50→10/89*r.N*scale≤ inflate*aae.p*I*aas r.G)
  (h₂:r.G≤45→10/89*r.N*scale≤ inflate*aae.p*I*gdd r.G):
  Profile p r:=by
 constructor
 intro d hd
 have hlim:=mul_nonneg (mul_nonneg m66.le p_pos.le) hi'
 have hbase:
   0<val (t79 d) ∧
   val (gb1 (p.tax.L₂*d))*r.N*scale≤ inflate*aae.p*I*val (t79 d):=by
  by_cases he:d≤50*unit
  · have h₂:val d≤50:=(val_le.mpr he).trans_eq (by rw[gcq];norm_num)
    have h₃:=(t5K hg hd).trans (t83 d he)
    have h₄:val (gb1 (p.tax.L₂*d))≤10/89:=
     (t87 _).trans (min_le_left _ _)
    exact⟨(t5L _).trans_le h₃,
     (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hn) gj8.le).trans
      ((h₁ (hd.trans h₂)).trans (mul_le_mul_of_nonneg_left h₃ hlim))⟩
  have hL:(phase.L₂:ℚ)≤p.tax.L₂:=Nat.cast_le.mpr hc.2
  have h₃:=(nkR hg hd).trans (ga3 d)
  have h₄:val (gb1 (p.tax.L₂*d))≤a5d (phase.L₂*r.G):=by
   apply gb2
   rw[gcp]
   exact mul_le_mul hL hd hg (Nat.cast_nonneg _)
  rw[t79,if_neg he]
  exact⟨(gc6.nkT Dual.slope _).trans_le h₃,
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hn) gj8.le).trans
    (h₀.trans (mul_le_mul_of_nonneg_left h₃ hlim))⟩
 have hall:
   0<val (t78 d) ∧
   val (gb1 (p.tax.L₂*d))*r.N*scale≤ inflate*aae.p*I*val (t78 d):=by
  by_cases hnarrow:t8a d
  · have hg':r.G≤45:=hd.trans (by simpa only[gcq,Nat.cast_ofNat] using (val_le.mpr hnarrow.2))
    have ha:=(gde hg hd).trans (t84 d hnarrow.1)
    have hr:val (gb1 (p.tax.L₂*d))≤10/89:=
     (t87 _).trans (min_le_left _ _)
    rw[t78,if_pos hnarrow,val_min,mul_min_of_nonneg _ _ hlim]
    exact⟨lt_min hbase.1 ((gdf _).trans_le ha),
     le_min hbase.2 ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hn) gj8.le).trans
      ((h₂ hg').trans (mul_le_mul_of_nonneg_left ha hlim)))⟩
  simpa only[t78,if_neg hnarrow] using hbase
 have hgap:=sub_nonneg.mpr hh
 have hi'':=hi.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hρ (by norm_num:(0:ℚ)≤4)) hgap)
 have hfin:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hi'' (mul_nonneg m66.le p_pos.le)) hall.1.le
 have ad3:val (kRC.cost p d)*val (t78 d) ≤
   (p.tax.high:ℚ)*val (gb1 (p.tax.L₂*d)):=
  (gbW _ _).trans_eq (gcp _ _)
 rw[add_comm,←le_sub_iff_add_le]
 apply le_of_mul_le_mul_right _ (mul_pos hall.1 gj8)
 linarith only[mul_le_mul_of_nonneg_right ad3 (mul_nonneg hn gj8.le),
  mul_le_mul_of_nonneg_left (hall.2.trans hfin) (Nat.cast_nonneg p.tax.high),
  mul_le_mul_of_nonneg_right (t85 hc) (mul_nonneg hgap hall.1.le)]
end ahk.Certificate.a9e.a9c.aAy.kRC
end
end
section
noncomputable section
namespace ahk.Shift.gd7
open ahk.Dual gd6
structure gd8 where
 beta:ℕ
 rho:ℕ
 first:ℕ
 d5e:List (ℕ×ℕ)
def effective(M n:ℕ):=max (76*88024) (G M n)
def gem(M n:ℕ):=
 max (1196*effective M n*effective M n+2*den) (7440*88024*effective M n)
def gec(M n:ℕ):=gem M n*2*28896*147152*1000/(den*88024*88024)
def geb(M n:ℕ):=gdd (Plane.fee θ (M/2) n)
def ges(M n:ℕ):=4*Plane.a θ*geb M n
local instance (h l w:ℕ):Decidable (gc4 h l w):=by unfold gc4;infer_instance
def gd9(M n A:ℕ):Bool:=
 decide (1000*M*(n+1)+250*(M+1)≤A ∧
  1000*(2*(M-2*n)*(n+1)+(2*n-1)*(M+2))≤A ∧
  (2*n-1)*2*88024*88024*den≤28896*28896*gem M n)
def geg(M n:ℕ)(rows:List (ℕ×gd8)):Bool:=
 match rows.lookup M with
 | none=>false
 | some v=>gep M n (gec M n) v.beta v.rho v.first v.d5e
def gef(M n:ℕ)(rows:List (ℕ×gd8)):Bool:=
 gd9 M n (gec M n) &&
 (decide (1000*gev M n≤gec M n) ||
  (decide (gc4 1144 (M-1) (2*n-1)) && geg M n rows))
def gew(n:ℕ)(rows:List (ℕ×gd8)):ℕ→Bool
 | 0=>true
 | k+1=>gef (2*n+k) n rows && gew n rows k
def gek(n:ℕ):=(7922160-118256*n)/28896+1-2*n
def gea(n:ℕ)(rows:List (ℕ×gd8)):Bool:=
 gew n rows (gek n)
variable{M n:ℕ}
theorem geh(M n:ℕ):
  (effective M n:ℚ)=2*88024*max 38 (Plane.fee θ (M/2) n):=by
 rw[effective,Nat.cast_max,mul_max_of_nonneg _ _ (by norm_num:(0:ℚ)≤2*88024)]
 congr 1
 · norm_num
 unfold G Plane.fee θ
 push_cast
 ring
theorem geu(M n:ℕ):
  (gem M n:ℚ)=den*geb M n:=by
 unfold gem geb gdd
 rw[Nat.cast_max,mul_max_of_nonneg _ _ (by positivity:(0:ℚ)≤ ↑den)]
 push_cast
 rw[geh]
 unfold den
 push_cast
 rw[max_comm]
 congr 1<;>ring
theorem ged(M n:ℕ):(gec M n:ℚ)≤1000*ges M n:=by
 have h:gec M n*(den*88024*88024)≤gem M n*2*28896*147152*1000:=
  Nat.div_mul_le_self _ _
 qify at h
 rw[geu] at h
 unfold ges Plane.a θ
 unfold den at h
 push_cast at h
 linarith only[h]
theorem gej(hn:1≤n)
  (h:(2*n-1)*2*88024*88024*den≤28896*28896*gem M n):
  2*(n:ℚ)-1≤gc6.c θ*geb M n:=by
 have hw:1≤2*n:=by omega
 qify [hw] at h
 rw[geu] at h
 unfold den at h
 push_cast at h
 unfold gc6.c θ
 linarith only[h]
theorem gei(hn:1≤n)(hm:2*n≤M)
  (h:gd9 M n (gec M n)=true):
  gc3 (M/2) n (ges M n) (gc6.c θ*geb M n):=by
 simp only[gd9,decide_eq_true_eq] at h
 obtain⟨h₁,h₂,h₃⟩:=h
 refine⟨?_,?_,gej hn h₃⟩
 · qify at h₁
   change 2*((M:ℚ)/2)*(n+1)+(2*((M:ℚ)/2)+1)/4≤ges M n
   linarith only[h₁,ged M n]
 · have hw:1≤2*n:=by omega
   qify [hw,hm] at h₂
   change 2*(((n:ℚ)+1)*(2*((M:ℚ)/2)-2*n)+((M:ℚ)/2+1)*(2*n-1))≤ges M n
   linarith only[h₂,ged M n]
theorem gee{rows:List (ℕ×gd8)}(hn:1≤n)(hm:2*n≤M)
  (h:gef M n rows=true):gc2 M n:=by
 simp only[gef,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 refine⟨gei hn hm h.1,?_⟩
 rcases h.2 with h|h
 · qify at h
   rw[gd6.total hn hm] at h
   apply Or.inl
   change gdp (M/2) n (M/2) n≤ges M n
   linarith only[h,ged M n]
 refine .inr ⟨h.1,?_⟩
 have hr:=h.2
 unfold geg at hr
 split at hr
 next=>exact Bool.noConfusion hr
 next v=>exact ger hn hm (ged M n) hr
theorem gel{t:ℕ}{rows:List (ℕ×gd8)}(hm:2*n≤M)
  (hu:M<2*n+t)(h:gew n rows t=true):
  gef M n rows=true:=by
 induction t with
 | zero=>omega
 | succ t ih=>
  rw[gew,Bool.and_eq_true] at h
  rcases eq_or_ne M (2*n+t) with h'|h'
  · exact h' ▸ h.1
  exact ih (by omega) h.2
end ahk.Shift.gd7
end
end
section
namespace ahk.Shift.gd7
def geC:ℕ→ List (ℕ×gd8)
 | 16=>[
  (165,⟨994,494,2467,[]⟩),
  (166,⟨987,504,2483,[]⟩),
  (167,⟨989,494,2500,[]⟩),
  (168,⟨991,498,2516,[]⟩),
  (169,⟨993,495,2533,[]⟩),
  (170,⟨995,498,2549,[]⟩),
  (171,⟨997,495,2566,[]⟩),
  (172,⟨999,498,2582,[]⟩)]
 | 17=>[
  (157,⟨995,494,2459,[]⟩),
  (158,⟨988,497,2476,[]⟩),
  (159,⟨981,507,2494,[]⟩),
  (160,⟨974,516,2511,[]⟩),
  (161,⟨968,519,2529,[]⟩),
  (162,⟨961,528,2546,[]⟩),
  (163,⟨963,519,2564,[]⟩),
  (164,⟨965,522,2581,[]⟩),
  (165,⟨966,519,2599,[]⟩),
  (166,⟨968,522,2616,[]⟩),
  (167,⟨970,513,2634,[]⟩),
  (168,⟨972,515,2651,[]⟩),
  (169,⟨973,512,2669,[]⟩),
  (170,⟨975,515,2686,[]⟩),
  (171,⟨977,506,2704,[]⟩),
  (172,⟨979,509,2721,[]⟩),
  (173,⟨981,506,2739,[]⟩),
  (174,⟨982,509,2756,[]⟩),
  (175,⟨984,500,2774,[]⟩),
  (176,⟨986,503,2791,[]⟩),
  (177,⟨988,500,2809,[]⟩),
  (178,⟨990,498,2826,[]⟩),
  (179,⟨991,495,2844,[]⟩),
  (180,⟨993,498,2861,[]⟩),
  (181,⟨995,495,2879,[]⟩),
  (182,⟨997,498,2896,[]⟩),
  (183,⟨999,495,2914,[]⟩)]
 | 18=>[
  (150,⟨997,497,2451,[]⟩),
  (151,⟨989,494,2470,[]⟩),
  (152,⟨982,504,2488,[]⟩),
  (153,⟨975,507,2507,[]⟩),
  (154,⟨968,517,2525,[]⟩),
  (155,⟨961,526,2544,[]⟩),
  (156,⟨954,536,2562,[]⟩),
  (157,⟨947,539,2581,[]⟩),
  (158,⟨941,548,2599,[]⟩),
  (159,⟨943,543,2618,[]⟩),
  (160,⟨944,541,2636,[]⟩),
  (161,⟨945,538,2655,[]⟩),
  (162,⟨947,541,2673,[]⟩),
  (163,⟨948,538,2692,[]⟩),
  (164,⟨950,540,2710,[]⟩),
  (165,⟨951,537,2729,[]⟩),
  (166,⟨953,534,2747,[]⟩),
  (167,⟨954,531,2766,[]⟩),
  (168,⟨956,533,2784,[]⟩),
  (169,⟨957,530,2803,[]⟩),
  (170,⟨959,527,2821,[]⟩),
  (171,⟨961,524,2840,[]⟩),
  (172,⟨962,527,2858,[]⟩),
  (173,⟨964,524,2877,[]⟩),
  (174,⟨965,527,2895,[]⟩),
  (175,⟨967,518,2914,[]⟩),
  (176,⟨969,520,2932,[]⟩),
  (177,⟨970,518,2951,[]⟩),
  (178,⟨972,515,2969,[]⟩),
  (179,⟨973,512,2988,[]⟩),
  (180,⟨975,514,3006,[]⟩),
  (181,⟨977,512,3025,[]⟩),
  (182,⟨979,509,3043,[]⟩),
  (183,⟨980,506,3062,[]⟩),
  (184,⟨982,509,3080,[]⟩),
  (185,⟨984,500,3099,[]⟩),
  (186,⟨985,503,3117,[]⟩),
  (187,⟨987,500,3136,[]⟩),
  (188,⟨989,503,3154,[]⟩),
  (189,⟨991,495,3173,[]⟩),
  (190,⟨992,498,3191,[]⟩),
  (191,⟨994,495,3210,[]⟩),
  (192,⟨996,498,3228,[]⟩),
  (193,⟨998,495,3247,[]⟩),
  (194,⟨999,498,3265,[]⟩)]
 | 19=>[
  (144,⟨997,497,2447,[]⟩),
  (145,⟨989,494,2467,[]⟩),
  (146,⟨982,504,2486,[]⟩),
  (147,⟨974,507,2506,[]⟩),
  (148,⟨966,518,2525,[]⟩),
  (149,⟨959,528,2545,[]⟩),
  (150,⟨952,537,2564,[]⟩),
  (151,⟨944,541,2584,[]⟩),
  (152,⟨937,550,2603,[]⟩),
  (153,⟨930,553,2623,[]⟩),
  (154,⟨925,563,2604,[(562,2636),(553,2642)]⟩),
  (155,⟨927,559,2658,[(556,2662)]⟩),
  (156,⟨928,562,2680,[(560,2681)]⟩),
  (157,⟨929,558,2701,[]⟩),
  (158,⟨930,555,2720,[]⟩),
  (159,⟨931,551,2740,[]⟩),
  (160,⟨932,554,2759,[]⟩),
  (161,⟨934,550,2779,[]⟩),
  (162,⟨935,553,2798,[]⟩),
  (163,⟨936,550,2818,[]⟩),
  (164,⟨938,553,2837,[]⟩),
  (165,⟨939,549,2857,[]⟩),
  (166,⟨940,546,2876,[]⟩),
  (167,⟨941,543,2896,[]⟩),
  (168,⟨943,545,2915,[]⟩),
  (169,⟨944,542,2935,[]⟩),
  (170,⟨945,545,2954,[]⟩),
  (171,⟨947,541,2974,[]⟩),
  (172,⟨948,539,2993,[]⟩),
  (173,⟨950,535,3013,[]⟩),
  (174,⟨951,538,3032,[]⟩),
  (175,⟨952,535,3052,[]⟩),
  (176,⟨954,538,3071,[]⟩),
  (177,⟨955,529,3091,[]⟩),
  (178,⟨957,532,3110,[]⟩),
  (179,⟨958,529,3130,[]⟩),
  (180,⟨960,531,3149,[]⟩),
  (181,⟨961,528,3169,[]⟩),
  (182,⟨963,525,3188,[]⟩),
  (183,⟨964,522,3208,[]⟩),
  (184,⟨966,525,3227,[]⟩),
  (185,⟨967,522,3247,[]⟩),
  (186,⟨969,519,3266,[]⟩),
  (187,⟨970,517,3286,[]⟩),
  (188,⟨972,519,3305,[]⟩),
  (189,⟨974,511,3325,[]⟩),
  (190,⟨975,514,3344,[]⟩),
  (191,⟨977,511,3364,[]⟩),
  (192,⟨978,514,3383,[]⟩),
  (193,⟨980,506,3403,[]⟩),
  (194,⟨982,508,3422,[]⟩),
  (195,⟨983,506,3442,[]⟩),
  (196,⟨985,503,3461,[]⟩)]
 | 20=>[
  (139,⟨995,493,2450,[]⟩),
  (140,⟨987,497,2470,[]⟩),
  (141,⟨979,500,2491,[]⟩),
  (142,⟨971,518,2511,[]⟩),
  (143,⟨963,522,2532,[]⟩),
  (144,⟨955,532,2552,[]⟩),
  (145,⟨947,539,2573,[]⟩),
  (146,⟨940,545,2593,[]⟩),
  (147,⟨933,548,2614,[]⟩),
  (148,⟨925,565,2634,[]⟩),
  (149,⟨918,568,2587,[(560,2620),(551,2651),(541,2655)]⟩),
  (150,⟨914,571,2480,[(568,2513),(559,2546),(551,2579),(542,2611),(532,2643),(523,2675)]⟩),
  (151,⟨915,567,2537,[(560,2570),(552,2603),(543,2635),(533,2667),(524,2696)]⟩),
  (152,⟨915,570,2560,[(562,2593),(553,2626),(544,2659),(535,2691),(525,2716)]⟩),
  (153,⟨916,566,2584,[(563,2617),(554,2650),(546,2683),(536,2715),(527,2737)]⟩),
  (154,⟨917,569,2607,[(565,2640),(556,2673),(547,2706),(538,2739),(528,2757)]⟩),
  (155,⟨918,565,2664,[(558,2697),(549,2730),(540,2763),(530,2778)]⟩),
  (156,⟨919,568,2687,[(560,2720),(551,2753),(542,2786),(532,2798)]⟩),
  (157,⟨920,565,2711,[(562,2744),(553,2777),(544,2810),(535,2819)]⟩),
  (158,⟨921,567,2734,[(564,2767),(556,2800),(547,2833),(537,2839)]⟩),
  (159,⟨922,565,2791,[(558,2824),(549,2857),(540,2860)]⟩),
  (160,⟨923,567,2814,[(561,2847),(552,2880)]⟩),
  (161,⟨924,563,2871,[(555,2901)]⟩),
  (162,⟨925,565,2894,[(558,2921)]⟩),
  (163,⟨926,556,2942,[]⟩),
  (164,⟨927,559,2962,[]⟩),
  (165,⟨929,555,2983,[]⟩),
  (166,⟨930,558,3003,[]⟩),
  (167,⟨931,555,3024,[]⟩),
  (168,⟨932,557,3044,[]⟩),
  (169,⟨933,554,3065,[]⟩),
  (170,⟨934,557,3085,[]⟩),
  (171,⟨936,548,3106,[]⟩),
  (172,⟨937,550,3126,[]⟩),
  (173,⟨938,547,3147,[]⟩),
  (174,⟨939,550,3167,[]⟩),
  (175,⟨940,546,3188,[]⟩),
  (176,⟨942,549,3208,[]⟩),
  (177,⟨943,546,3229,[]⟩),
  (178,⟨944,543,3249,[]⟩),
  (179,⟨946,540,3270,[]⟩),
  (180,⟨947,542,3290,[]⟩),
  (181,⟨948,539,3311,[]⟩),
  (182,⟨950,539,3331,[]⟩),
  (183,⟨951,533,3352,[]⟩),
  (184,⟨952,536,3372,[]⟩),
  (185,⟨954,533,3393,[]⟩),
  (186,⟨955,536,3413,[]⟩),
  (187,⟨956,533,3434,[]⟩),
  (188,⟨958,530,3454,[]⟩),
  (189,⟨959,527,3475,[]⟩),
  (190,⟨961,530,3495,[]⟩),
  (191,⟨962,527,3516,[]⟩),
  (192,⟨963,529,3536,[]⟩)]
 | 21=>[
  (134,⟨998,497,2440,[]⟩),
  (135,⟨989,493,2462,[]⟩),
  (136,⟨981,504,2483,[]⟩),
  (137,⟨972,513,2505,[]⟩),
  (138,⟨964,519,2526,[]⟩),
  (139,⟨956,529,2548,[]⟩),
  (140,⟨948,540,2569,[]⟩),
  (141,⟨940,543,2591,[]⟩),
  (142,⟨932,554,2612,[]⟩),
  (143,⟨925,561,2634,[]⟩),
  (144,⟨917,567,2642,[(566,2655)]⟩),
  (145,⟨910,570,2506,[(569,2539),(560,2572),(552,2604),(543,2636),(533,2669),(524,2677)]⟩),
  (146,⟨906,580,2397,[(578,2431),(570,2465),(563,2498),(555,2531),(546,2564),(537,2597),(528,2630),(519,2662),(509,2694),(499,2698)]⟩),
  (147,⟨906,576,2456,[(570,2490),(562,2524),(554,2557),(545,2590),(537,2623),(527,2656),(518,2688),(508,2720)]⟩),
  (148,⟨907,579,2447,[(577,2481),(569,2515),(561,2549),(553,2582),(545,2615),(536,2648),(527,2681),(517,2714),(507,2741)]⟩),
  (149,⟨907,575,2507,[(569,2540),(561,2574),(553,2608),(544,2641),(535,2674),(526,2707),(517,2740),(507,2763)]⟩),
  (150,⟨908,578,2497,[(576,2531),(568,2565),(560,2599),(552,2633),(544,2666),(535,2699),(526,2732),(516,2765),(507,2784)]⟩),
  (151,⟨909,574,2556,[(568,2591),(560,2624),(552,2658),(544,2692),(535,2725),(526,2758),(516,2791),(506,2806)]⟩),
  (152,⟨909,577,2547,[(576,2581),(568,2615),(560,2649),(552,2683),(544,2717),(535,2750),(526,2783),(516,2816),(506,2827)]⟩),
  (153,⟨910,573,2606,[(568,2640),(560,2675),(552,2708),(544,2742),(535,2776),(526,2809),(516,2842),(507,2849)]⟩),
  (154,⟨911,576,2631,[(568,2665),(561,2699),(552,2733),(544,2767),(535,2801),(526,2834),(517,2867),(507,2870)]⟩),
  (155,⟨912,572,2656,[(569,2690),(561,2724),(553,2759),(545,2792),(536,2826),(527,2860),(517,2892)]⟩),
  (156,⟨912,575,2680,[(570,2715),(562,2749),(554,2783),(545,2817),(536,2851),(527,2885),(518,2913)]⟩),
  (157,⟨913,571,2705,[(570,2740),(562,2774),(554,2808),(546,2843),(537,2876),(528,2910),(519,2935)]⟩),
  (158,⟨914,574,2729,[(571,2764),(563,2799),(555,2833),(547,2867),(538,2901),(529,2935),(520,2956)]⟩),
  (159,⟨915,570,2789,[(564,2824),(556,2858),(548,2892),(539,2927),(530,2960),(521,2978)]⟩),
  (160,⟨916,573,2813,[(566,2848),(558,2883),(549,2917),(541,2951),(532,2985),(522,2999)]⟩),
  (161,⟨917,569,2838,[(567,2873),(559,2908),(551,2942),(542,2976),(533,3011),(524,3021)]⟩),
  (162,⟨917,572,2862,[(569,2897),(561,2932),(552,2967),(544,3001),(535,3035),(526,3042)]⟩),
  (163,⟨918,568,2922,[(562,2957),(554,2992),(546,3026),(537,3060),(527,3064)]⟩),
  (164,⟨919,571,2946,[(564,2981),(556,3016),(548,3051),(539,3085)]⟩),
  (165,⟨920,568,2971,[(566,3006),(558,3041),(550,3076),(541,3107)]⟩),
  (166,⟨921,570,2995,[(569,3030),(561,3065),(552,3100),(543,3128)]⟩),
  (167,⟨922,561,3090,[(555,3125),(546,3150)]⟩),
  (168,⟨923,563,3114,[(557,3149),(549,3171)]⟩),
  (169,⟨924,561,3139,[(560,3174),(551,3193)]⟩),
  (170,⟨925,563,3198,[(554,3214)]⟩),
  (171,⟨926,561,3223,[(558,3236)]⟩),
  (172,⟨927,561,3257,[]⟩),
  (173,⟨928,559,3279,[]⟩),
  (174,⟨929,561,3300,[]⟩),
  (175,⟨930,558,3322,[]⟩),
  (176,⟨932,555,3343,[]⟩),
  (177,⟨933,552,3365,[]⟩),
  (178,⟨934,554,3386,[]⟩),
  (179,⟨935,551,3408,[]⟩),
  (180,⟨936,554,3429,[]⟩),
  (181,⟨937,550,3451,[]⟩),
  (182,⟨938,553,3472,[]⟩),
  (183,⟨940,544,3494,[]⟩),
  (184,⟨941,547,3515,[]⟩),
  (185,⟨942,544,3537,[]⟩),
  (186,⟨943,546,3558,[]⟩),
  (187,⟨944,544,3580,[]⟩),
  (188,⟨946,546,3601,[]⟩)]
 | 22=>[
  (130,⟨997,497,2441,[]⟩),
  (131,⟨988,493,2464,[]⟩),
  (132,⟨979,504,2486,[]⟩),
  (133,⟨970,512,2509,[]⟩),
  (134,⟨961,527,2531,[]⟩),
  (135,⟨953,535,2554,[]⟩),
  (136,⟨944,541,2576,[]⟩),
  (137,⟨936,545,2599,[]⟩),
  (138,⟨928,559,2621,[]⟩),
  (139,⟨920,566,2644,[]⟩),
  (140,⟨912,576,2637,[(570,2666)]⟩),
  (141,⟨905,582,2469,[(580,2502),(572,2535),(564,2568),(556,2601),(547,2633),(538,2665),(529,2689)]⟩),
  (142,⟨901,582,2428,[(576,2462),(569,2496),(561,2529),(553,2562),(544,2595),(535,2628),(526,2661),(517,2693),(507,2711)]⟩),
  (143,⟨902,582,2421,[(581,2456),(574,2489),(566,2523),(558,2557),(550,2590),(542,2623),(533,2656),(524,2689),(514,2721),(504,2734)]⟩),
  (144,⟨902,588,2414,[(586,2448),(579,2482),(572,2516),(564,2550),(556,2584),(548,2617),(539,2650),(530,2683),(521,2716),(512,2749),(502,2756)]⟩),
  (145,⟨902,584,2475,[(577,2509),(570,2544),(562,2577),(554,2611),(546,2645),(537,2678),(528,2711),(519,2744),(509,2777),(499,2779)]⟩),
  (146,⟨902,587,2467,[(582,2502),(575,2536),(568,2570),(560,2604),(552,2638),(544,2672),(535,2705),(526,2738),(517,2771),(507,2801)]⟩),
  (147,⟨903,583,2494,[(581,2529),(573,2563),(566,2597),(558,2632),(550,2665),(542,2699),(533,2733),(524,2766),(515,2799),(505,2824)]⟩),
  (148,⟨903,586,2520,[(579,2555),(572,2590),(564,2624),(556,2658),(548,2692),(540,2726),(531,2760),(522,2793),(513,2826),(503,2846)]⟩),
  (149,⟨904,582,2547,[(578,2582),(570,2617),(563,2651),(555,2685),(547,2720),(538,2753),(530,2787),(521,2821),(511,2854),(502,2869)]⟩),
  (150,⟨904,584,2538,[(583,2573),(576,2608),(569,2643),(561,2678),(554,2712),(545,2746),(537,2780),(528,2814),(519,2848),(510,2881),(500,2891)]⟩),
  (151,⟨905,582,2600,[(575,2635),(568,2670),(560,2705),(552,2739),(544,2773),(536,2808),(527,2841),(518,2875),(509,2909),(499,2914)]⟩),
  (152,⟨905,583,2591,[(581,2626),(574,2661),(567,2696),(559,2731),(551,2766),(543,2800),(535,2834),(526,2868),(517,2902),(507,2936)]⟩),
  (153,⟨906,582,2617,[(580,2653),(573,2688),(566,2723),(558,2758),(550,2793),(542,2827),(534,2861),(525,2896),(516,2929),(506,2959)]⟩),
  (154,⟨906,582,2643,[(580,2679),(572,2714),(565,2749),(557,2784),(550,2819),(541,2854),(533,2888),(524,2922),(515,2956),(505,2981)]⟩),
  (155,⟨907,578,2705,[(572,2741),(564,2776),(557,2811),(549,2846),(541,2881),(532,2915),(523,2949),(514,2984),(505,3004)]⟩),
  (156,⟨907,581,2695,[(579,2731),(571,2767),(564,2802),(556,2837),(548,2872),(540,2907),(532,2942),(523,2976),(514,3010),(504,3026)]⟩),
  (157,⟨908,577,2757,[(571,2793),(564,2829),(556,2864),(548,2899),(540,2934),(531,2969),(523,3003),(513,3037),(504,3049)]⟩),
  (158,⟨909,580,2747,[(578,2783),(571,2819),(563,2855),(556,2890),(548,2925),(540,2960),(531,2995),(522,3030),(513,3064),(504,3071)]⟩),
  (159,⟨909,576,2810,[(571,2845),(563,2881),(556,2917),(548,2952),(540,2987),(531,3022),(522,3057),(513,3091),(504,3094)]⟩),
  (160,⟨910,579,2799,[(578,2835),(571,2871),(564,2907),(556,2943),(548,2978),(540,3013),(531,3048),(522,3083),(513,3116)]⟩),
  (161,⟨911,575,2861,[(571,2898),(564,2933),(556,2969),(548,3005),(540,3040),(532,3075),(523,3110),(514,3139)]⟩),
  (162,⟨911,578,2887,[(572,2923),(564,2959),(557,2995),(549,3031),(540,3066),(532,3101),(523,3136),(514,3161)]⟩),
  (163,⟨912,575,2913,[(572,2949),(565,2986),(557,3021),(549,3057),(541,3093),(532,3128),(524,3163),(515,3184)]⟩),
  (164,⟨913,577,2939,[(573,2975),(565,3011),(558,3047),(550,3083),(542,3119),(533,3154),(524,3189),(515,3206)]⟩),
  (165,⟨914,574,3001,[(566,3037),(559,3074),(551,3109),(543,3145),(534,3181),(525,3216),(516,3229)]⟩),
  (166,⟨914,576,2990,[(574,3027),(567,3063),(560,3099),(552,3135),(544,3171),(535,3207),(526,3242),(517,3251)]⟩),
  (167,⟨915,573,3053,[(568,3089),(561,3125),(553,3162),(545,3197),(536,3233),(528,3269),(518,3274)]⟩),
  (168,⟨916,575,3078,[(569,3115),(562,3151),(554,3187),(546,3223),(538,3259),(529,3295),(520,3296)]⟩),
  (169,⟨917,566,3141,[(563,3177),(556,3213),(547,3250),(539,3285),(530,3319)]⟩),
  (170,⟨918,569,3166,[(565,3203),(557,3239),(549,3275),(541,3311),(532,3341)]⟩),
  (171,⟨919,565,3229,[(559,3265),(551,3301),(542,3338),(534,3364)]⟩),
  (172,⟨919,568,3254,[(561,3291),(553,3327),(544,3363),(536,3386)]⟩),
  (173,⟨920,564,3280,[(563,3317),(555,3353),(547,3389),(538,3409)]⟩),
  (174,⟨921,567,3305,[(565,3342),(557,3379),(549,3415),(540,3431)]⟩),
  (175,⟨922,564,3368,[(559,3405),(551,3441),(543,3454)]⟩),
  (176,⟨923,566,3393,[(562,3430),(554,3467),(545,3476)]⟩),
  (177,⟨924,563,3456,[(556,3493),(548,3499)]⟩),
  (178,⟨925,565,3481,[(559,3518),(551,3521)]⟩),
  (179,⟨926,562,3544,[]⟩),
  (180,⟨927,565,3566,[]⟩),
  (181,⟨928,559,3589,[]⟩),
  (182,⟨929,559,3611,[]⟩),
  (183,⟨930,559,3634,[]⟩),
  (184,⟨931,558,3656,[]⟩)]
 | 23=>[
  (127,⟨990,493,2456,[]⟩),
  (128,⟨981,504,2479,[]⟩),
  (129,⟨972,512,2503,[]⟩),
  (130,⟨962,520,2526,[]⟩),
  (131,⟨954,534,2550,[]⟩),
  (132,⟨945,542,2573,[]⟩),
  (133,⟨936,546,2597,[]⟩),
  (134,⟨928,557,2620,[]⟩),
  (135,⟨919,560,2644,[]⟩),
  (136,⟨911,578,2667,[]⟩),
  (137,⟨903,581,2544,[(577,2577),(569,2610),(560,2642),(551,2674),(542,2691)]⟩),
  (138,⟨900,584,2473,[(583,2507),(575,2540),(567,2573),(559,2606),(551,2639),(542,2672),(533,2704),(523,2714)]⟩),
  (139,⟨900,580,2502,[(579,2536),(571,2570),(563,2603),(555,2636),(547,2669),(538,2702),(529,2734),(519,2738)]⟩),
  (140,⟨900,583,2531,[(575,2565),(568,2599),(560,2632),(551,2665),(543,2698),(534,2731),(524,2761)]⟩),
  (141,⟨900,579,2561,[(572,2594),(564,2628),(556,2662),(547,2695),(539,2728),(530,2761),(520,2785)]⟩),
  (142,⟨900,589,2521,[(583,2555),(576,2589),(568,2623),(560,2657),(552,2691),(544,2724),(535,2757),(526,2790),(516,2808)]⟩),
  (143,⟨900,585,2550,[(580,2584),(573,2618),(565,2653),(557,2686),(549,2720),(540,2754),(531,2787),(522,2820),(513,2832)]⟩),
  (144,⟨900,588,2543,[(584,2578),(577,2613),(569,2647),(562,2681),(554,2715),(546,2749),(537,2783),(528,2816),(519,2849),(509,2855)]⟩),
  (145,⟨901,584,2572,[(581,2607),(574,2642),(566,2676),(559,2710),(551,2745),(542,2778),(534,2812),(525,2846),(516,2879)]⟩),
  (146,⟨901,587,2565,[(585,2600),(578,2635),(571,2670),(564,2705),(556,2739),(548,2773),(539,2807),(531,2841),(522,2875),(512,2902)]⟩),
  (147,⟨901,583,2629,[(576,2664),(569,2699),(561,2734),(553,2768),(545,2802),(537,2837),(528,2870),(519,2904),(509,2926)]⟩),
  (148,⟨901,586,2622,[(580,2657),(573,2692),(566,2727),(558,2762),(551,2797),(542,2831),(534,2865),(525,2899),(516,2933),(507,2949)]⟩),
  (149,⟨901,582,2650,[(578,2686),(571,2721),(564,2756),(556,2791),(548,2826),(540,2860),(531,2894),(523,2929),(513,2962),(504,2973)]⟩),
  (150,⟨902,584,2642,[(583,2678),(576,2714),(569,2749),(561,2784),(554,2819),(546,2854),(538,2889),(529,2923),(520,2957),(511,2991),(501,2996)]⟩),
  (151,⟨902,580,2706,[(574,2742),(567,2778),(559,2813),(552,2848),(544,2883),(535,2918),(527,2952),(518,2986),(509,3020)]⟩),
  (152,⟨902,583,2698,[(579,2734),(572,2770),(565,2806),(557,2841),(550,2876),(542,2911),(533,2946),(525,2981),(516,3015),(506,3043)]⟩),
  (153,⟨903,579,2726,[(577,2763),(570,2798),(563,2834),(555,2870),(548,2905),(540,2940),(531,2975),(523,3010),(514,3044),(504,3067)]⟩),
  (154,⟨903,582,2754,[(576,2790),(569,2826),(561,2862),(554,2898),(546,2933),(538,2968),(529,3003),(521,3038),(512,3073),(502,3090)]⟩),
  (155,⟨903,578,2782,[(574,2818),(567,2855),(560,2890),(552,2926),(544,2962),(536,2997),(528,3032),(519,3067),(510,3102),(501,3114)]⟩),
  (156,⟨904,581,2773,[(580,2810),(573,2846),(566,2882),(558,2918),(551,2954),(543,2990),(535,3025),(526,3060),(518,3095),(508,3130),(499,3137)]⟩),
  (157,⟨904,578,2838,[(572,2874),(565,2910),(557,2947),(550,2982),(542,3018),(533,3054),(525,3089),(516,3124),(507,3159),(498,3161)]⟩),
  (158,⟨905,580,2828,[(577,2865),(571,2902),(563,2938),(556,2974),(548,3010),(540,3046),(532,3082),(524,3117),(515,3152),(506,3184)]⟩),
  (159,⟨905,583,2856,[(577,2893),(570,2930),(562,2966),(555,3002),(547,3039),(539,3074),(531,3110),(523,3146),(514,3181),(505,3208)]⟩),
  (160,⟨906,579,2883,[(576,2920),(569,2957),(562,2994),(554,3030),(546,3066),(539,3102),(530,3138),(522,3174),(513,3209),(504,3231)]⟩),
  (161,⟨906,582,2911,[(575,2948),(568,2985),(561,3022),(553,3058),(546,3094),(538,3131),(530,3166),(521,3202),(512,3238),(503,3255)]⟩),
  (162,⟨907,578,2938,[(574,2975),(567,3012),(560,3049),(553,3086),(545,3122),(537,3158),(529,3194),(520,3230),(511,3266),(502,3278)]⟩),
  (163,⟨907,581,2966,[(574,3003),(567,3040),(560,3077),(552,3114),(545,3150),(537,3186),(528,3223),(520,3258),(511,3294),(502,3302)]⟩),
  (164,⟨908,578,2993,[(574,3030),(567,3067),(559,3104),(552,3141),(544,3178),(536,3214),(528,3250),(519,3286),(511,3322),(501,3325)]⟩),
  (165,⟨909,578,3020,[(573,3058),(566,3095),(559,3132),(552,3169),(544,3206),(536,3242),(528,3278),(519,3315),(510,3349)]⟩),
  (166,⟨909,582,3009,[(580,3047),(573,3085),(566,3122),(559,3159),(552,3196),(544,3233),(536,3270),(528,3306),(519,3342),(510,3372)]⟩),
  (167,⟨910,578,3074,[(573,3112),(566,3150),(559,3187),(552,3224),(544,3261),(536,3298),(528,3334),(519,3370),(510,3396)]⟩),
  (168,⟨910,581,3063,[(580,3101),(574,3139),(567,3177),(559,3214),(552,3251),(544,3288),(536,3325),(528,3362),(519,3398),(511,3419)]⟩),
  (169,⟨911,578,3129,[(574,3166),(567,3204),(560,3242),(552,3279),(545,3316),(537,3353),(528,3390),(520,3426),(511,3443)]⟩),
  (170,⟨912,574,3193,[(567,3231),(560,3269),(553,3306),(545,3343),(537,3380),(529,3417),(520,3454),(511,3466)]⟩),
  (171,⟨913,571,3221,[(568,3258),(561,3296),(553,3334),(546,3371),(538,3408),(529,3445),(521,3482),(512,3490)]⟩),
  (172,⟨913,574,3247,[(569,3285),(562,3323),(554,3361),(546,3398),(538,3435),(530,3472),(522,3509),(513,3513)]⟩),
  (173,⟨914,570,3313,[(562,3350),(555,3388),(547,3426),(539,3463),(531,3500),(523,3537)]⟩),
  (174,⟨915,573,3301,[(571,3339),(563,3377),(556,3415),(548,3453),(540,3490),(532,3527),(524,3560)]⟩),
  (175,⟨916,569,3366,[(564,3405),(557,3442),(549,3480),(542,3518),(533,3555),(525,3584)]⟩),
  (176,⟨916,572,3393,[(566,3431),(558,3469),(551,3507),(543,3545),(535,3582),(526,3607)]⟩),
  (177,⟨917,569,3420,[(567,3458),(560,3497),(552,3534),(544,3572),(536,3610),(528,3631)]⟩),
  (178,⟨918,571,3447,[(569,3485),(561,3523),(554,3561),(546,3599),(538,3637),(529,3654)]⟩),
  (179,⟨919,568,3512,[(563,3550),(555,3589),(548,3626),(540,3664),(531,3678)]⟩),
  (180,⟨920,570,3539,[(565,3577),(557,3615),(550,3653),(541,3691),(533,3701)]⟩)]
 | 24=>[
  (123,⟨997,492,2438,[]⟩),
  (124,⟨987,496,2462,[]⟩),
  (125,⟨977,511,2487,[]⟩),
  (126,⟨968,512,2511,[]⟩),
  (127,⟨958,524,2536,[]⟩),
  (128,⟨949,536,2560,[]⟩),
  (129,⟨940,540,2585,[]⟩),
  (130,⟨931,554,2609,[]⟩),
  (131,⟨922,562,2634,[]⟩),
  (132,⟨914,575,2631,[(568,2658)]⟩),
  (133,⟨905,576,2500,[(571,2533),(563,2566),(554,2599),(545,2631),(536,2663),(527,2683)]⟩),
  (134,⟨903,579,2464,[(575,2498),(567,2531),(559,2564),(551,2597),(542,2630),(533,2663),(524,2695),(514,2707)]⟩),
  (135,⟨902,583,2462,[(582,2495),(574,2529),(566,2563),(558,2596),(550,2629),(541,2662),(532,2695),(523,2727),(513,2732)]⟩),
  (136,⟨902,586,2492,[(581,2526),(574,2560),(566,2594),(558,2627),(549,2660),(541,2693),(532,2726),(522,2756)]⟩),
  (137,⟨902,581,2558,[(573,2591),(565,2625),(557,2659),(549,2692),(540,2725),(531,2758),(522,2781)]⟩),
  (138,⟨901,584,2554,[(580,2588),(573,2622),(565,2656),(557,2690),(549,2723),(540,2756),(531,2789),(522,2805)]⟩),
  (139,⟨901,580,2619,[(573,2654),(565,2687),(557,2721),(549,2755),(540,2788),(531,2821),(522,2830)]⟩),
  (140,⟨901,583,2616,[(580,2650),(573,2684),(565,2718),(557,2752),(549,2786),(540,2819),(531,2852),(522,2854)]⟩),
  (141,⟨901,579,2681,[(573,2715),(565,2750),(557,2783),(549,2817),(540,2851),(531,2879)]⟩),
  (142,⟨900,589,2642,[(588,2677),(581,2712),(573,2746),(565,2780),(557,2814),(549,2848),(540,2882),(531,2903)]⟩),
  (143,⟨900,585,2673,[(584,2708),(577,2743),(569,2777),(561,2811),(553,2846),(545,2879),(536,2913),(527,2928)]⟩),
  (144,⟨900,588,2668,[(587,2703),(580,2738),(573,2773),(565,2808),(557,2842),(549,2876),(540,2910),(532,2944),(522,2952)]⟩),
  (145,⟨900,584,2699,[(583,2734),(576,2769),(569,2804),(561,2839),(553,2873),(545,2907),(536,2942),(527,2975),(518,2977)]⟩),
  (146,⟨900,587,2729,[(580,2764),(573,2799),(565,2834),(557,2869),(549,2904),(541,2938),(532,2972),(523,3001)]⟩),
  (147,⟨900,583,2759,[(577,2795),(569,2830),(562,2865),(554,2900),(546,2935),(537,2969),(529,3003),(520,3026)]⟩),
  (148,⟨900,586,2753,[(580,2789),(573,2825),(566,2860),(558,2895),(550,2930),(542,2965),(534,3000),(525,3034),(516,3050)]⟩),
  (149,⟨900,582,2784,[(577,2819),(570,2855),(563,2891),(555,2926),(547,2961),(539,2996),(530,3031),(521,3065),(512,3075)]⟩),
  (150,⟨900,584,2777,[(581,2813),(574,2849),(567,2885),(560,2921),(552,2956),(544,2991),(536,3026),(527,3061),(518,3096),(509,3099)]⟩),
  (151,⟨900,580,2807,[(578,2843),(571,2880),(564,2915),(557,2951),(549,2987),(541,3022),(532,3057),(524,3092),(515,3124)]⟩),
  (152,⟨901,583,2837,[(576,2873),(569,2909),(561,2945),(554,2981),(546,3017),(538,3052),(530,3087),(521,3122),(512,3148)]⟩),
  (153,⟨901,586,2830,[(580,2867),(573,2903),(566,2939),(559,2976),(551,3011),(543,3047),(535,3083),(527,3118),(518,3153),(509,3173)]⟩),
  (154,⟨901,589,2822,[(584,2859),(578,2896),(571,2933),(564,2969),(556,3005),(549,3041),(541,3077),(532,3113),(524,3148),(515,3183),(506,3197)]⟩),
  (155,⟨901,585,2852,[(582,2889),(575,2926),(568,2963),(561,2999),(554,3035),(546,3072),(538,3107),(530,3143),(521,3179),(513,3214),(503,3222)]⟩),
  (156,⟨901,588,2844,[(587,2881),(580,2918),(573,2955),(566,2992),(559,3029),(552,3065),(544,3101),(536,3137),(528,3173),(519,3209),(510,3244),(501,3246)]⟩),
  (157,⟨902,584,2911,[(578,2948),(571,2985),(564,3022),(557,3059),(549,3095),(542,3131),(534,3168),(525,3203),(517,3239),(508,3271)]⟩),
  (158,⟨902,586,2902,[(583,2940),(576,2977),(569,3014),(562,3051),(555,3088),(547,3125),(540,3161),(532,3197),(523,3233),(515,3269),(506,3295)]⟩),
  (159,⟨902,583,2931,[(581,2969),(574,3007),(568,3044),(560,3081),(553,3118),(546,3155),(538,3191),(530,3227),(521,3264),(513,3299),(504,3320)]⟩),
  (160,⟨903,585,2960,[(579,2998),(573,3036),(566,3073),(559,3110),(551,3147),(544,3184),(536,3221),(528,3257),(519,3293),(511,3329),(502,3344)]⟩),
  (161,⟨903,582,2990,[(578,3027),(571,3065),(564,3103),(557,3140),(550,3177),(542,3214),(534,3251),(526,3287),(518,3323),(509,3360),(500,3369)]⟩),
  (162,⟨903,584,2980,[(583,3018),(577,3056),(570,3094),(563,3132),(556,3169),(548,3206),(541,3243),(533,3280),(525,3317),(516,3353),(507,3389),(498,3393)]⟩),
  (163,⟨904,581,3047,[(575,3086),(569,3123),(562,3161),(554,3199),(547,3236),(539,3273),(531,3310),(523,3347),(515,3383),(506,3418)]⟩),
  (164,⟨904,583,3038,[(581,3076),(574,3114),(567,3152),(560,3190),(553,3228),(546,3265),(538,3302),(530,3339),(522,3376),(513,3413),(505,3442)]⟩),
  (165,⟨905,580,3105,[(573,3143),(566,3182),(559,3219),(552,3257),(545,3295),(537,3332),(529,3369),(521,3406),(512,3443),(503,3467)]⟩),
  (166,⟨905,582,3095,[(579,3134),(572,3172),(565,3210),(558,3248),(551,3286),(544,3324),(536,3361),(528,3398),(520,3435),(511,3472),(502,3491)]⟩),
  (167,⟨906,579,3124,[(578,3163),(571,3201),(565,3239),(558,3278),(550,3315),(543,3353),(535,3391),(527,3428),(519,3465),(510,3502),(501,3516)]⟩),
  (168,⟨906,581,3152,[(577,3191),(571,3230),(564,3268),(557,3306),(550,3344),(542,3382),(534,3420),(526,3457),(518,3494),(509,3531),(501,3540)]⟩),
  (169,⟨907,578,3181,[(577,3220),(570,3259),(563,3297),(556,3335),(549,3374),(542,3411),(534,3449),(526,3487),(517,3524),(509,3561),(500,3565)]⟩),
  (170,⟨907,580,3209,[(576,3248),(570,3287),(563,3326),(556,3364),(549,3402),(541,3440),(533,3478),(525,3516),(517,3553),(508,3589)]⟩),
  (171,⟨908,577,3238,[(576,3277),(569,3316),(563,3355),(556,3393),(548,3431),(541,3470),(533,3507),(525,3545),(517,3583),(508,3614)]⟩),
  (172,⟨908,579,3266,[(576,3305),(569,3344),(562,3383),(555,3422),(548,3460),(541,3498),(533,3536),(525,3574),(516,3612),(508,3638)]⟩),
  (173,⟨909,576,3334,[(569,3373),(562,3412),(555,3451),(548,3489),(540,3527),(533,3566),(525,3603),(516,3641),(508,3663)]⟩),
  (174,⟨910,579,3323,[(576,3362),(569,3401),(562,3440),(555,3479),(548,3518),(540,3556),(533,3594),(525,3632),(516,3670),(508,3687)]⟩),
  (175,⟨910,575,3391,[(569,3430),(562,3469),(555,3508),(548,3547),(541,3585),(533,3623),(525,3662),(516,3699),(508,3712)]⟩)]
 | 25=>[
  (120,⟨997,496,2435,[]⟩),
  (121,⟨987,492,2461,[]⟩),
  (122,⟨977,511,2486,[]⟩),
  (123,⟨967,517,2512,[]⟩),
  (124,⟨957,531,2537,[]⟩),
  (125,⟨947,533,2563,[]⟩),
  (126,⟨938,552,2588,[]⟩),
  (127,⟨929,552,2614,[]⟩),
  (128,⟨920,567,2630,[(561,2639)]⟩),
  (129,⟨911,572,2469,[(568,2502),(560,2535),(551,2568),(543,2600),(534,2632),(524,2665)]⟩),
  (130,⟨909,574,2435,[(573,2469),(565,2502),(557,2535),(549,2568),(540,2601),(531,2634),(522,2666),(512,2690)]⟩),
  (131,⟨908,572,2468,[(571,2502),(563,2536),(555,2569),(546,2602),(538,2635),(529,2668),(519,2700),(509,2716)]⟩),
  (132,⟨907,581,2467,[(576,2501),(568,2535),(561,2569),(552,2602),(544,2635),(535,2668),(526,2701),(517,2734),(507,2741)]⟩),
  (133,⟨906,576,2500,[(574,2535),(566,2568),(558,2602),(550,2636),(542,2669),(533,2702),(524,2735),(514,2767)]⟩),
  (134,⟨906,579,2533,[(572,2567),(564,2601),(556,2635),(548,2669),(540,2702),(531,2735),(522,2768),(512,2792)]⟩),
  (135,⟨905,575,2566,[(570,2600),(563,2635),(555,2668),(547,2702),(538,2736),(529,2769),(520,2802),(510,2818)]⟩),
  (136,⟨904,578,2564,[(576,2599),(569,2633),(561,2667),(553,2701),(545,2735),(536,2769),(527,2802),(518,2835),(509,2843)]⟩),
  (137,⟨904,581,2597,[(575,2632),(568,2666),(560,2700),(552,2735),(544,2768),(535,2802),(526,2836),(517,2869)]⟩),
  (138,⟨903,584,2594,[(581,2629),(574,2664),(566,2699),(559,2733),(551,2767),(542,2801),(534,2835),(525,2869),(515,2894)]⟩),
  (139,⟨903,580,2662,[(573,2697),(565,2732),(558,2766),(550,2800),(541,2835),(533,2868),(524,2902),(514,2920)]⟩),
  (140,⟨902,583,2659,[(579,2694),(572,2729),(565,2764),(557,2799),(549,2833),(540,2867),(532,2901),(523,2935),(513,2945)]⟩),
  (141,⟨902,579,2727,[(571,2762),(564,2797),(556,2832),(548,2866),(540,2900),(531,2935),(522,2968),(513,2971)]⟩),
  (142,⟨902,582,2724,[(578,2759),(571,2794),(563,2829),(556,2864),(548,2899),(539,2933),(530,2967),(521,2996)]⟩),
  (143,⟨901,585,2756,[(578,2792),(571,2827),(563,2862),(555,2897),(547,2932),(539,2966),(530,3000),(521,3022)]⟩),
  (144,⟨901,588,2752,[(585,2788),(578,2824),(570,2859),(563,2894),(555,2929),(547,2964),(539,2999),(530,3033),(521,3047)]⟩),
  (145,⟨901,584,2820,[(577,2856),(570,2892),(563,2927),(555,2962),(547,2997),(538,3032),(530,3066),(521,3073)]⟩),
  (146,⟨901,587,2816,[(585,2852),(578,2888),(570,2924),(563,2959),(555,2994),(547,3029),(538,3064),(530,3098)]⟩),
  (147,⟨901,583,2885,[(578,2920),(570,2956),(563,2992),(555,3027),(547,3062),(539,3097),(530,3124)]⟩),
  (148,⟨900,586,2880,[(585,2916),(578,2952),(571,2988),(563,3024),(555,3059),(547,3094),(539,3129),(530,3149)]⟩),
  (149,⟨900,582,2912,[(581,2948),(574,2985),(567,3020),(559,3056),(551,3092),(543,3127),(535,3162),(526,3175)]⟩),
  (150,⟨900,584,2944,[(577,2980),(570,3016),(563,3052),(555,3088),(547,3124),(539,3159),(531,3194),(522,3200)]⟩),
  (151,⟨900,580,2976,[(574,3012),(567,3048),(559,3085),(551,3120),(543,3156),(535,3192),(527,3226)]⟩),
  (152,⟨900,590,2933,[(584,2970),(577,3007),(570,3044),(563,3080),(556,3116),(548,3152),(540,3188),(531,3224),(523,3251)]⟩),
  (153,⟨900,586,2965,[(581,3002),(574,3039),(567,3076),(560,3112),(552,3148),(544,3185),(536,3220),(528,3256),(519,3277)]⟩),
  (154,⟨900,589,2959,[(584,2996),(578,3033),(571,3070),(564,3107),(556,3144),(549,3180),(541,3216),(533,3252),(524,3288),(515,3302)]⟩),
  (155,⟨900,585,2990,[(581,3028),(575,3065),(568,3102),(561,3139),(553,3176),(545,3212),(537,3248),(529,3285),(521,3320),(512,3328)]⟩),
  (156,⟨900,588,2983,[(585,3021),(579,3059),(572,3096),(565,3133),(558,3170),(550,3207),(542,3244),(534,3280),(526,3316),(517,3352),(508,3353)]⟩),
  (157,⟨900,584,3015,[(583,3052),(576,3090),(569,3128),(562,3165),(555,3202),(547,3239),(539,3276),(531,3312),(523,3348),(514,3379)]⟩),
  (158,⟨901,586,3045,[(580,3083),(573,3121),(566,3159),(559,3196),(552,3233),(544,3270),(537,3307),(528,3344),(520,3380),(511,3404)]⟩),
  (159,⟨901,583,3076,[(577,3115),(571,3152),(564,3190),(557,3228),(549,3265),(542,3302),(534,3339),(526,3376),(517,3412),(508,3430)]⟩),
  (160,⟨901,585,3069,[(582,3107),(575,3145),(568,3183),(561,3221),(554,3259),(547,3296),(539,3333),(531,3370),(523,3407),(514,3444),(506,3455)]⟩),
  (161,⟨901,582,3100,[(579,3138),(573,3176),(566,3215),(559,3252),(552,3290),(544,3328),(537,3365),(529,3402),(520,3439),(512,3476),(503,3481)]⟩),
  (162,⟨901,584,3130,[(577,3169),(571,3207),(564,3245),(557,3283),(550,3321),(542,3359),(534,3396),(526,3433),(518,3470),(509,3506)]⟩),
  (163,⟨902,581,3161,[(575,3200),(569,3238),(562,3276),(555,3315),(547,3352),(540,3390),(532,3428),(524,3465),(516,3502),(507,3532)]⟩),
  (164,⟨902,583,3152,[(580,3191),(573,3230),(567,3269),(560,3307),(553,3345),(545,3383),(538,3421),(530,3459),(522,3496),(514,3533),(505,3557)]⟩),
  (165,⟨902,586,3144,[(584,3183),(578,3222),(572,3261),(565,3300),(558,3338),(551,3376),(544,3415),(536,3452),(528,3490),(520,3528),(512,3565),(503,3583)]⟩),
  (166,⟨902,588,3174,[(583,3213),(576,3252),(570,3291),(563,3330),(556,3369),(549,3407),(542,3445),(534,3483),(526,3521),(518,3559),(510,3596),(501,3608)]⟩),
  (167,⟨903,585,3204,[(581,3244),(575,3283),(568,3322),(562,3361),(555,3400),(548,3438),(540,3476),(533,3515),(525,3552),(516,3590),(508,3628),(499,3634)]⟩),
  (168,⟨903,587,3194,[(586,3234),(580,3274),(574,3313),(567,3352),(560,3391),(553,3430),(546,3469),(539,3507),(531,3545),(523,3583),(515,3621),(506,3659)]⟩),
  (169,⟨904,584,3264,[(579,3304),(572,3344),(566,3383),(559,3422),(552,3461),(545,3500),(537,3538),(530,3576),(522,3615),(513,3652),(505,3685)]⟩),
  (170,⟨904,586,3254,[(584,3294),(577,3334),(571,3374),(564,3413),(558,3452),(551,3491),(543,3530),(536,3569),(528,3607),(520,3645),(512,3683),(503,3710)]⟩),
  (171,⟨904,583,3325,[(576,3364),(570,3404),(563,3444),(557,3483),(550,3522),(542,3561),(535,3600),(527,3638),(519,3676),(511,3715),(502,3736)]⟩)]
 | 26=>[
  (118,⟨990,496,2451,[]⟩),
  (119,⟨980,509,2478,[]⟩),
  (120,⟨969,513,2504,[]⟩),
  (121,⟨959,525,2531,[]⟩),
  (122,⟨949,538,2557,[]⟩),
  (123,⟨939,550,2584,[]⟩),
  (124,⟨930,553,2610,[]⟩),
  (125,⟨920,565,2517,[(561,2549),(552,2581),(543,2614),(534,2637)]⟩),
  (126,⟨918,569,2486,[(567,2519),(559,2552),(551,2585),(542,2617),(532,2649),(522,2663)]⟩),
  (127,⟨917,569,2522,[(562,2555),(554,2588),(545,2621),(536,2653),(527,2685),(517,2690)]⟩),
  (128,⟨916,569,2524,[(566,2557),(558,2590),(549,2623),(540,2656),(531,2689),(521,2716)]⟩),
  (129,⟨914,571,2525,[(569,2559),(561,2593),(553,2626),(544,2659),(535,2692),(526,2725),(517,2743)]⟩),
  (130,⟨913,574,2526,[(573,2560),(565,2594),(557,2628),(549,2661),(540,2694),(531,2727),(522,2760),(512,2769)]⟩),
  (131,⟨912,570,2561,[(569,2596),(561,2629),(553,2663),(545,2697),(536,2730),(527,2763),(518,2796)]⟩),
  (132,⟨911,573,2596,[(566,2630),(558,2664),(550,2698),(541,2732),(532,2765),(523,2798),(514,2822)]⟩),
  (133,⟨910,569,2631,[(562,2665),(555,2700),(546,2733),(538,2767),(529,2801),(520,2834),(510,2849)]⟩),
  (134,⟨910,572,2631,[(567,2666),(559,2700),(551,2734),(543,2768),(535,2802),(526,2836),(516,2869),(507,2875)]⟩),
  (135,⟨909,575,2631,[(572,2666),(564,2701),(557,2735),(549,2769),(540,2804),(532,2837),(523,2871),(513,2902)]⟩),
  (136,⟨908,578,2630,[(577,2665),(569,2700),(562,2735),(554,2770),(546,2804),(538,2838),(529,2872),(520,2906),(510,2928)]⟩),
  (137,⟨907,574,2700,[(567,2735),(560,2770),(552,2805),(544,2839),(535,2873),(526,2908),(517,2941),(508,2955)]⟩),
  (138,⟨906,577,2699,[(572,2734),(565,2769),(557,2804),(550,2839),(541,2874),(533,2908),(524,2942),(515,2976),(505,2981)]⟩),
  (139,⟨906,573,2733,[(571,2769),(563,2804),(556,2839),(548,2874),(539,2909),(531,2943),(522,2977),(513,3008)]⟩),
  (140,⟨905,583,2731,[(576,2767),(569,2803),(561,2838),(554,2873),(546,2908),(538,2943),(529,2978),(520,3012),(511,3034)]⟩),
  (141,⟨905,579,2766,[(575,2801),(567,2837),(560,2873),(552,2908),(544,2943),(536,2978),(527,3013),(518,3047),(509,3061)]⟩),
  (142,⟨904,582,2763,[(580,2799),(573,2835),(566,2871),(559,2907),(551,2942),(543,2977),(534,3012),(526,3047),(517,3082),(508,3087)]⟩),
  (143,⟨904,578,2833,[(572,2870),(565,2905),(557,2941),(550,2977),(542,3012),(533,3047),(525,3082),(516,3114)]⟩),
  (144,⟨903,581,2831,[(578,2867),(571,2903),(564,2939),(556,2975),(549,3011),(540,3046),(532,3081),(523,3116),(514,3140)]⟩),
  (145,⟨903,577,2901,[(570,2937),(563,2974),(555,3009),(548,3045),(540,3081),(531,3116),(522,3151),(513,3167)]⟩),
  (146,⟨902,587,2861,[(583,2898),(577,2935),(569,2971),(562,3007),(555,3043),(547,3079),(539,3115),(530,3150),(522,3185),(513,3193)]⟩),
  (147,⟨902,583,2932,[(576,2969),(569,3005),(562,3041),(554,3078),(546,3113),(538,3149),(530,3185),(521,3220)]⟩),
  (148,⟨902,586,2928,[(582,2965),(576,3002),(568,3039),(561,3075),(554,3111),(546,3147),(538,3183),(529,3219),(521,3246)]⟩),
  (149,⟨901,589,2962,[(582,2999),(575,3036),(568,3073),(561,3109),(553,3145),(545,3182),(537,3217),(529,3253),(520,3273)]⟩),
  (150,⟨901,589,2958,[(588,2995),(582,3032),(575,3069),(568,3106),(561,3143),(553,3179),(545,3215),(537,3251),(529,3287),(520,3299)]⟩),
  (151,⟨901,589,2991,[(588,3029),(582,3066),(575,3103),(568,3140),(561,3177),(553,3213),(545,3249),(537,3286),(529,3321),(520,3326)]⟩),
  (152,⟨901,589,3024,[(588,3062),(582,3099),(575,3136),(568,3173),(561,3210),(553,3247),(545,3283),(537,3319),(529,3352)]⟩),
  (153,⟨901,589,3095,[(582,3133),(575,3170),(568,3207),(561,3244),(553,3281),(545,3317),(537,3353),(529,3379)]⟩),
  (154,⟨900,589,3128,[(582,3166),(575,3203),(568,3240),(561,3277),(553,3314),(546,3351),(538,3387),(529,3405)]⟩),
  (155,⟨900,589,3124,[(585,3161),(579,3199),(572,3237),(565,3274),(557,3311),(550,3348),(542,3385),(533,3421),(525,3432)]⟩),
  (156,⟨900,589,3118,[(588,3156),(582,3194),(575,3232),(568,3270),(561,3307),(553,3344),(546,3381),(538,3418),(529,3455),(521,3458)]⟩),
  (157,⟨900,589,3151,[(585,3189),(578,3228),(571,3265),(564,3303),(557,3341),(550,3378),(542,3415),(534,3452),(526,3485)]⟩),
  (158,⟨900,589,3145,[(588,3184),(582,3222),(575,3260),(568,3298),(561,3336),(554,3374),(546,3411),(538,3448),(530,3485),(522,3511)]⟩),
  (159,⟨900,589,3178,[(585,3217),(578,3255),(572,3293),(565,3332),(558,3369),(550,3407),(543,3445),(535,3482),(527,3519),(518,3538)]⟩),
  (160,⟨900,589,3171,[(588,3210),(582,3249),(575,3288),(569,3326),(562,3364),(555,3402),(547,3440),(539,3478),(531,3515),(523,3552),(515,3564)]⟩),
  (161,⟨900,589,3204,[(585,3243),(579,3282),(572,3321),(566,3359),(559,3397),(551,3436),(544,3473),(536,3511),(528,3549),(520,3586),(511,3591)]⟩),
  (162,⟨900,591,3197,[(589,3236),(583,3275),(576,3314),(570,3353),(563,3392),(556,3430),(548,3468),(541,3506),(533,3544),(525,3582),(517,3617)]⟩),
  (163,⟨900,589,3229,[(586,3269),(580,3308),(574,3347),(567,3386),(560,3425),(553,3463),(546,3501),(538,3540),(530,3577),(522,3615),(514,3644)]⟩),
  (164,⟨901,589,3261,[(584,3301),(577,3340),(571,3379),(564,3418),(557,3457),(550,3496),(543,3534),(535,3572),(527,3610),(519,3648),(511,3670)]⟩),
  (165,⟨901,589,3254,[(587,3293),(581,3333),(575,3373),(568,3412),(562,3451),(555,3490),(548,3529),(540,3567),(533,3605),(525,3644),(516,3681),(508,3697)]⟩),
  (166,⟨901,589,3285,[(585,3325),(579,3365),(573,3405),(566,3444),(559,3483),(552,3522),(545,3561),(538,3600),(530,3638),(522,3676),(514,3714),(505,3723)]⟩),
  (167,⟨901,589,3317,[(583,3358),(577,3397),(570,3437),(564,3477),(557,3516),(550,3555),(543,3594),(535,3633),(528,3671),(520,3709),(511,3748),(503,3750)]⟩)]
 | 27=>[
  (115,⟨997,492,2434,[]⟩),
  (116,⟨986,496,2461,[]⟩),
  (117,⟨975,509,2489,[]⟩),
  (118,⟨964,522,2516,[]⟩),
  (119,⟨954,529,2544,[]⟩),
  (120,⟨943,547,2571,[]⟩),
  (121,⟨933,550,2599,[]⟩),
  (122,⟨931,554,2626,[]⟩),
  (123,⟨930,550,2654,[]⟩),
  (124,⟨928,553,2681,[]⟩),
  (125,⟨926,557,2662,[(554,2694),(544,2709)]⟩),
  (126,⟨925,560,2666,[(555,2699),(546,2732),(537,2736)]⟩),
  (127,⟨923,564,2671,[(557,2704),(548,2737),(539,2764)]⟩),
  (128,⟨922,567,2675,[(559,2708),(550,2741),(541,2774),(532,2791)]⟩),
  (129,⟨920,567,2678,[(561,2712),(553,2746),(544,2779),(535,2812),(525,2819)]⟩),
  (130,⟨919,567,2681,[(564,2715),(555,2749),(547,2783),(538,2816),(529,2846)]⟩),
  (131,⟨918,567,2684,[(566,2718),(558,2753),(550,2786),(541,2820),(532,2854),(523,2874)]⟩),
  (132,⟨917,567,2721,[(561,2755),(553,2789),(545,2823),(536,2857),(527,2891),(518,2901)]⟩),
  (133,⟨915,569,2723,[(565,2758),(557,2792),(549,2826),(540,2861),(531,2894),(522,2928),(513,2929)]⟩),
  (134,⟨914,572,2724,[(568,2759),(560,2794),(552,2829),(544,2863),(536,2897),(527,2931),(517,2956)]⟩),
  (135,⟨913,568,2761,[(564,2796),(556,2831),(548,2866),(540,2900),(531,2934),(522,2969),(513,2984)]⟩),
  (136,⟨912,571,2762,[(568,2797),(561,2832),(553,2867),(545,2902),(536,2937),(527,2971),(518,3005),(509,3011)]⟩),
  (137,⟨911,574,2762,[(572,2798),(565,2834),(557,2869),(549,2904),(541,2939),(533,2974),(524,3008),(515,3039)]⟩),
  (138,⟨911,577,2762,[(576,2798),(569,2834),(562,2870),(554,2905),(546,2940),(538,2975),(529,3010),(520,3045),(511,3066)]⟩),
  (139,⟨910,573,2835,[(566,2870),(559,2906),(551,2942),(543,2977),(535,3012),(526,3047),(517,3082),(508,3094)]⟩),
  (140,⟨909,576,2834,[(571,2870),(563,2906),(556,2942),(548,2978),(540,3013),(532,3048),(523,3083),(514,3118),(505,3121)]⟩),
  (141,⟨908,572,2870,[(568,2906),(561,2943),(553,2978),(546,3014),(537,3050),(529,3085),(520,3120),(511,3149)]⟩),
  (142,⟨907,582,2832,[(580,2869),(573,2906),(566,2942),(559,2978),(551,3014),(543,3050),(535,3086),(527,3121),(518,3156),(509,3176)]⟩),
  (143,⟨907,578,2905,[(571,2942),(564,2978),(557,3014),(549,3051),(541,3086),(533,3122),(524,3158),(516,3193),(506,3204)]⟩),
  (144,⟨906,581,2903,[(576,2940),(569,2977),(562,3014),(555,3050),(547,3086),(539,3122),(531,3158),(522,3194),(513,3229),(504,3231)]⟩),
  (145,⟨905,585,2902,[(581,2939),(574,2976),(568,3013),(560,3050),(553,3086),(545,3122),(537,3159),(529,3194),(520,3230),(512,3259)]⟩),
  (146,⟨905,585,2937,[(580,2974),(573,3011),(566,3048),(559,3085),(551,3122),(544,3158),(536,3194),(527,3230),(519,3266),(510,3286)]⟩),
  (147,⟨904,585,2972,[(578,3010),(572,3047),(565,3084),(557,3121),(550,3158),(542,3194),(534,3230),(526,3267),(517,3302),(508,3314)]⟩),
  (148,⟨904,586,2969,[(584,3007),(577,3045),(570,3082),(563,3119),(556,3156),(549,3193),(541,3230),(533,3266),(524,3302),(516,3338),(507,3341)]⟩),
  (149,⟨903,585,3005,[(583,3042),(576,3080),(569,3118),(562,3155),(555,3192),(548,3229),(540,3266),(532,3302),(523,3338),(515,3369)]⟩),
  (150,⟨903,585,3039,[(582,3077),(575,3115),(568,3153),(561,3190),(554,3227),(547,3264),(539,3301),(531,3338),(522,3374),(514,3396)]⟩),
  (151,⟨903,585,3074,[(581,3113),(575,3150),(568,3188),(561,3226),(553,3263),(546,3300),(538,3337),(530,3374),(521,3410),(513,3424)]⟩),
  (152,⟨902,585,3109,[(581,3147),(574,3185),(567,3223),(560,3261),(553,3298),(545,3335),(537,3372),(529,3409),(521,3446),(512,3451)]⟩),
  (153,⟨902,585,3144,[(580,3182),(573,3221),(567,3258),(559,3296),(552,3334),(545,3371),(537,3408),(529,3445),(520,3479)]⟩),
  (154,⟨902,585,3179,[(580,3217),(573,3255),(566,3293),(559,3331),(552,3369),(544,3406),(536,3443),(528,3480),(520,3506)]⟩),
  (155,⟨901,585,3214,[(579,3252),(573,3290),(566,3329),(559,3366),(551,3404),(544,3442),(536,3479),(528,3516),(519,3534)]⟩),
  (156,⟨901,588,3209,[(586,3248),(579,3287),(573,3325),(566,3363),(559,3401),(551,3439),(544,3477),(536,3514),(528,3551),(519,3561)]⟩),
  (157,⟨901,585,3283,[(579,3322),(573,3360),(566,3398),(559,3437),(551,3474),(544,3512),(536,3550),(528,3587),(519,3589)]⟩),
  (158,⟨901,586,3317,[(579,3356),(573,3395),(566,3433),(559,3471),(551,3509),(544,3547),(536,3585),(528,3616)]⟩),
  (159,⟨900,585,3352,[(579,3391),(573,3430),(566,3468),(559,3506),(551,3545),(544,3582),(536,3620),(528,3644)]⟩),
  (160,⟨900,585,3386,[(580,3425),(573,3464),(566,3503),(559,3541),(552,3579),(544,3617),(536,3655),(528,3671)]⟩),
  (161,⟨900,585,3382,[(583,3421),(576,3460),(569,3499),(563,3538),(555,3576),(548,3614),(540,3653),(532,3690),(524,3699)]⟩),
  (162,⟨900,591,3376,[(586,3416),(579,3455),(573,3494),(566,3533),(559,3572),(552,3611),(544,3649),(537,3687),(529,3725),(520,3726)]⟩),
  (163,⟨900,587,3410,[(582,3450),(576,3490),(569,3529),(562,3568),(555,3607),(548,3646),(541,3684),(533,3722),(525,3754)]⟩)]
 | 28=>[
  (113,⟨995,492,2437,[]⟩),
  (114,⟨984,496,2465,[]⟩),
  (115,⟨972,510,2494,[]⟩),
  (116,⟨961,528,2522,[]⟩),
  (117,⟨951,528,2551,[]⟩),
  (118,⟨949,530,2579,[]⟩),
  (119,⟨946,534,2608,[]⟩),
  (120,⟨944,546,2636,[]⟩),
  (121,⟨942,542,2665,[]⟩),
  (122,⟨940,546,2693,[]⟩),
  (123,⟨938,546,2722,[]⟩),
  (124,⟨936,546,2750,[]⟩),
  (125,⟨934,549,2779,[]⟩),
  (126,⟨932,552,2807,[]⟩),
  (127,⟨930,548,2836,[]⟩),
  (128,⟨929,560,2855,[(551,2864)]⟩),
  (129,⟨927,563,2827,[(560,2861),(551,2893)]⟩),
  (130,⟨926,564,2832,[(561,2866),(552,2900),(544,2921)]⟩),
  (131,⟨924,562,2871,[(554,2906),(545,2939),(536,2950)]⟩),
  (132,⟨923,565,2841,[(564,2876),(556,2910),(547,2944),(538,2978)]⟩),
  (133,⟨921,564,2880,[(558,2915),(549,2949),(541,2983),(532,3007)]⟩),
  (134,⟨920,564,2883,[(560,2918),(552,2953),(543,2988),(535,3022),(526,3035)]⟩),
  (135,⟨919,564,2887,[(563,2922),(555,2957),(546,2992),(538,3027),(529,3061),(520,3064)]⟩),
  (136,⟨918,571,2889,[(565,2925),(557,2960),(549,2995),(541,3030),(532,3065),(523,3092)]⟩),
  (137,⟨916,567,2927,[(561,2963),(553,2999),(545,3034),(536,3069),(527,3104),(518,3121)]⟩),
  (138,⟨915,570,2929,[(564,2965),(556,3001),(548,3037),(540,3072),(531,3107),(523,3142),(513,3149)]⟩),
  (139,⟨914,566,2967,[(560,3004),(552,3039),(544,3075),(536,3111),(527,3146),(518,3178)]⟩),
  (140,⟨913,576,2932,[(571,2969),(563,3005),(556,3041),(548,3077),(540,3113),(532,3149),(523,3184),(514,3206)]⟩),
  (141,⟨912,572,2970,[(567,3007),(560,3043),(552,3079),(544,3116),(536,3151),(528,3187),(519,3223),(510,3235)]⟩),
  (142,⟨911,575,2970,[(571,3007),(564,3044),(556,3081),(549,3117),(541,3153),(533,3189),(524,3225),(515,3261),(506,3263)]⟩),
  (143,⟨911,571,3008,[(568,3045),(561,3082),(553,3119),(546,3155),(538,3191),(529,3228),(521,3263),(512,3292)]⟩),
  (144,⟨910,574,3008,[(572,3045),(565,3082),(558,3119),(550,3156),(543,3193),(535,3229),(526,3265),(518,3301),(509,3320)]⟩),
  (145,⟨909,582,3007,[(576,3045),(570,3083),(563,3120),(555,3157),(548,3194),(540,3231),(532,3267),(523,3303),(515,3340),(506,3349)]⟩),
  (146,⟨908,582,3006,[(581,3044),(574,3082),(567,3120),(560,3157),(553,3194),(545,3231),(537,3268),(529,3305),(521,3341),(512,3377)]⟩),
  (147,⟨908,582,3043,[(579,3082),(572,3119),(565,3157),(558,3195),(550,3232),(543,3269),(535,3306),(527,3343),(518,3379),(510,3406)]⟩),
  (148,⟨907,582,3080,[(577,3118),(570,3156),(563,3194),(556,3232),(548,3269),(541,3306),(533,3343),(525,3380),(516,3417),(507,3434)]⟩),
  (149,⟨906,582,3079,[(581,3117),(575,3155),(568,3194),(561,3231),(554,3269),(546,3307),(539,3344),(531,3381),(523,3418),(514,3455),(505,3463)]⟩),
  (150,⟨906,584,3115,[(580,3154),(573,3192),(566,3230),(559,3268),(552,3306),(545,3344),(537,3381),(529,3418),(521,3455),(512,3491)]⟩),
  (151,⟨905,582,3152,[(578,3191),(572,3229),(565,3267),(558,3306),(550,3343),(543,3381),(535,3419),(527,3456),(519,3493),(510,3520)]⟩),
  (152,⟨905,583,3188,[(577,3227),(570,3266),(563,3304),(556,3342),(549,3380),(542,3418),(534,3456),(526,3493),(517,3530),(509,3548)]⟩),
  (153,⟨904,582,3225,[(576,3264),(569,3303),(562,3341),(555,3379),(548,3418),(540,3455),(532,3493),(524,3531),(516,3568),(507,3577)]⟩),
  (154,⟨904,582,3222,[(581,3261),(574,3300),(568,3339),(561,3378),(554,3416),(547,3454),(539,3492),(531,3530),(523,3568),(515,3605)]⟩),
  (155,⟨903,582,3259,[(580,3298),(574,3337),(567,3376),(560,3415),(553,3453),(546,3491),(538,3530),(530,3567),(522,3605),(514,3634)]⟩),
  (156,⟨903,588,3255,[(585,3295),(579,3334),(573,3373),(566,3412),(559,3451),(552,3490),(545,3528),(537,3566),(529,3604),(521,3642),(513,3662)]⟩),
  (157,⟨902,584,3331,[(579,3371),(572,3410),(565,3449),(558,3488),(551,3527),(544,3565),(536,3603),(529,3642),(520,3679),(512,3691)]⟩),
  (158,⟨902,586,3327,[(584,3367),(578,3407),(571,3446),(565,3485),(558,3524),(551,3563),(543,3602),(536,3640),(528,3678),(520,3716),(511,3719)]⟩),
  (159,⟨902,583,3403,[(578,3443),(571,3483),(564,3522),(557,3561),(550,3600),(543,3639),(535,3677),(527,3715),(519,3748)]⟩)]
 | 29=>[
  (111,⟨996,492,2434,[]⟩),
  (112,⟨984,496,2463,[]⟩),
  (113,⟨974,509,2493,[]⟩),
  (114,⟨971,514,2522,[]⟩),
  (115,⟨968,509,2552,[]⟩),
  (116,⟨965,522,2581,[]⟩),
  (117,⟨962,526,2611,[]⟩),
  (118,⟨959,527,2640,[]⟩),
  (119,⟨957,527,2670,[]⟩),
  (120,⟨954,530,2699,[]⟩),
  (121,⟨952,527,2729,[]⟩),
  (122,⟨949,538,2758,[]⟩),
  (123,⟨947,541,2788,[]⟩),
  (124,⟨945,544,2817,[]⟩),
  (125,⟨943,544,2847,[]⟩),
  (126,⟨941,544,2876,[]⟩),
  (127,⟨939,544,2906,[]⟩),
  (128,⟨937,552,2935,[]⟩),
  (129,⟨935,547,2965,[]⟩),
  (130,⟨933,551,2994,[]⟩),
  (131,⟨931,547,3024,[]⟩),
  (132,⟨930,558,3053,[]⟩),
  (133,⟨928,561,3033,[(558,3068),(549,3083)]⟩),
  (134,⟨927,562,3038,[(559,3073),(550,3108),(541,3112)]⟩),
  (135,⟨925,562,3044,[(560,3079),(551,3114),(543,3142)]⟩),
  (136,⟨924,563,3048,[(561,3084),(553,3119),(544,3154),(536,3171)]⟩),
  (137,⟨922,562,3088,[(555,3124),(547,3160),(538,3195),(529,3201)]⟩),
  (138,⟨921,563,3092,[(557,3128),(549,3164),(540,3200),(532,3230)]⟩),
  (139,⟨920,566,3096,[(559,3132),(551,3169),(543,3204),(535,3240),(526,3260)]⟩),
  (140,⟨919,569,3099,[(562,3136),(554,3172),(546,3208),(538,3244),(529,3280),(520,3289)]⟩),
  (141,⟨917,565,3102,[(564,3139),(557,3176),(549,3212),(541,3248),(533,3285),(524,3319)]⟩),
  (142,⟨916,568,3104,[(567,3141),(560,3178),(552,3215),(544,3252),(536,3288),(528,3324),(519,3348)]⟩),
  (143,⟨915,571,3106,[(570,3144),(563,3181),(555,3218),(548,3255),(540,3292),(532,3328),(523,3364),(514,3378)]⟩),
  (144,⟨914,574,3107,[(573,3145),(566,3183),(559,3220),(551,3257),(544,3294),(536,3331),(527,3368),(519,3404),(510,3407)]⟩),
  (145,⟨913,570,3184,[(563,3222),(555,3260),(548,3297),(540,3334),(532,3371),(523,3408),(515,3437)]⟩),
  (146,⟨912,579,3147,[(573,3185),(566,3223),(559,3261),(552,3299),(544,3336),(536,3373),(528,3410),(520,3447),(511,3466)]⟩),
  (147,⟨912,579,3148,[(577,3186),(570,3224),(563,3263),(556,3300),(548,3338),(541,3376),(533,3413),(525,3450),(516,3487),(507,3496)]⟩),
  (148,⟨911,579,3186,[(574,3225),(567,3263),(560,3301),(553,3339),(545,3377),(538,3415),(530,3452),(521,3489),(513,3525)]⟩),
  (149,⟨910,579,3186,[(578,3225),(571,3264),(564,3302),(557,3340),(550,3379),(542,3416),(535,3454),(527,3492),(518,3529),(510,3555)]⟩),
  (150,⟨909,579,3224,[(575,3263),(568,3302),(562,3341),(555,3379),(547,3417),(540,3455),(532,3493),(524,3531),(516,3568),(507,3584)]⟩),
  (151,⟨908,579,3263,[(573,3302),(566,3341),(559,3380),(552,3418),(545,3456),(537,3495),(529,3532),(521,3570),(513,3608),(504,3614)]⟩),
  (152,⟨908,579,3262,[(577,3301),(571,3340),(564,3379),(557,3418),(550,3457),(543,3495),(535,3533),(527,3571),(519,3609),(510,3643)]⟩),
  (153,⟨907,579,3300,[(575,3340),(569,3379),(562,3418),(555,3457),(548,3496),(540,3534),(533,3572),(525,3611),(517,3648),(508,3673)]⟩),
  (154,⟨906,582,3298,[(580,3338),(573,3378),(567,3417),(560,3456),(553,3495),(546,3534),(538,3573),(531,3611),(523,3649),(515,3687),(506,3702)]⟩),
  (155,⟨906,579,3337,[(578,3376),(572,3416),(565,3456),(558,3495),(551,3534),(544,3573),(537,3612),(529,3650),(521,3688),(513,3727),(504,3732)]⟩)]
 | 30=>[
  (110,⟨998,496,2455,[]⟩),
  (111,⟨994,492,2486,[]⟩),
  (112,⟨990,496,2516,[]⟩),
  (113,⟨987,492,2547,[]⟩),
  (114,⟨983,505,2577,[]⟩),
  (115,⟨980,509,2608,[]⟩),
  (116,⟨977,505,2638,[]⟩),
  (117,⟨973,509,2669,[]⟩),
  (118,⟨970,513,2699,[]⟩),
  (119,⟨968,509,2730,[]⟩),
  (120,⟨965,526,2760,[]⟩),
  (121,⟨962,525,2791,[]⟩),
  (122,⟨959,526,2821,[]⟩),
  (123,⟨957,526,2852,[]⟩),
  (124,⟨954,529,2882,[]⟩),
  (125,⟨952,526,2913,[]⟩),
  (126,⟨950,536,2943,[]⟩),
  (127,⟨947,540,2974,[]⟩),
  (128,⟨945,543,3004,[]⟩),
  (129,⟨943,543,3035,[]⟩),
  (130,⟨941,543,3065,[]⟩),
  (131,⟨939,543,3096,[]⟩),
  (132,⟨937,550,3126,[]⟩),
  (133,⟨936,546,3157,[]⟩),
  (134,⟨934,549,3187,[]⟩),
  (135,⟨932,560,3218,[]⟩),
  (136,⟨931,560,3239,[(556,3248)]⟩),
  (137,⟨929,559,3245,[(556,3279)]⟩),
  (138,⟨927,563,3251,[(556,3287),(548,3309)]⟩),
  (139,⟨926,560,3257,[(557,3293),(549,3330),(541,3340)]⟩),
  (140,⟨925,562,3262,[(558,3299),(550,3335),(542,3370)]⟩),
  (141,⟨923,560,3304,[(552,3341),(544,3377),(535,3401)]⟩),
  (142,⟨922,561,3308,[(554,3345),(546,3382),(538,3419),(529,3431)]⟩),
  (143,⟨921,564,3275,[(563,3313),(556,3350),(548,3387),(540,3424),(532,3461),(523,3462)]⟩),
  (144,⟨920,567,3278,[(566,3316),(558,3354),(551,3391),(543,3428),(535,3465),(526,3492)]⟩),
  (145,⟨918,563,3320,[(561,3357),(553,3395),(546,3433),(538,3470),(529,3507),(521,3523)]⟩),
  (146,⟨917,573,3284,[(570,3322),(563,3360),(556,3398),(549,3436),(541,3474),(533,3511),(524,3548),(516,3553)]⟩),
  (147,⟨916,569,3325,[(566,3363),(559,3401),(552,3440),(544,3477),(536,3515),(528,3553),(520,3584)]⟩),
  (148,⟨915,577,3287,[(576,3326),(569,3365),(562,3404),(555,3442),(548,3480),(540,3518),(532,3556),(524,3594),(515,3614)]⟩),
  (149,⟨914,575,3328,[(572,3367),(565,3406),(558,3445),(551,3483),(544,3521),(536,3560),(528,3597),(520,3635),(511,3645)]⟩),
  (150,⟨913,577,3329,[(575,3368),(569,3407),(562,3446),(555,3485),(547,3524),(540,3562),(532,3600),(524,3638),(516,3675)]⟩),
  (151,⟨912,577,3369,[(572,3409),(565,3448),(558,3487),(551,3526),(544,3565),(536,3603),(529,3641),(520,3680),(512,3706)]⟩)]
 | 31=>[
  (114,⟨996,496,2630,[]⟩),
  (115,⟨993,492,2662,[]⟩),
  (116,⟨989,496,2693,[]⟩),
  (117,⟨986,492,2725,[]⟩),
  (118,⟨982,505,2756,[]⟩),
  (119,⟨979,509,2788,[]⟩),
  (120,⟨976,505,2819,[]⟩),
  (121,⟨973,509,2851,[]⟩),
  (122,⟨970,513,2882,[]⟩),
  (123,⟨967,525,2914,[]⟩),
  (124,⟨965,525,2945,[]⟩),
  (125,⟨962,525,2977,[]⟩),
  (126,⟨959,528,3008,[]⟩),
  (127,⟨957,525,3040,[]⟩),
  (128,⟨955,528,3071,[]⟩),
  (129,⟨952,532,3103,[]⟩),
  (130,⟨950,541,3134,[]⟩),
  (131,⟨948,539,3166,[]⟩),
  (132,⟨946,542,3197,[]⟩),
  (133,⟨944,541,3229,[]⟩),
  (134,⟨942,542,3260,[]⟩),
  (135,⟨940,545,3292,[]⟩),
  (136,⟨938,549,3323,[]⟩),
  (137,⟨936,545,3355,[]⟩),
  (138,⟨935,548,3386,[]⟩),
  (139,⟨933,558,3418,[]⟩),
  (140,⟨931,558,3449,[]⟩),
  (141,⟨930,558,3465,[(554,3481)]⟩),
  (142,⟨928,561,3471,[(554,3508),(546,3512)]⟩),
  (143,⟨927,558,3478,[(555,3515),(547,3544)]⟩),
  (144,⟨926,560,3483,[(556,3521),(548,3558),(540,3575)]⟩),
  (145,⟨924,558,3489,[(557,3526),(550,3564),(541,3602),(533,3607)]⟩),
  (146,⟨923,566,3493,[(559,3531),(551,3569),(543,3607),(535,3638)]⟩),
  (147,⟨922,562,3498,[(561,3536),(553,3574),(545,3613),(537,3650),(529,3670)]⟩)]
 | 32=>[
  (117,⟨999,493,2779,[]⟩),
  (118,⟨995,496,2811,[]⟩),
  (119,⟨992,493,2844,[]⟩),
  (120,⟨988,496,2876,[]⟩),
  (121,⟨985,493,2909,[]⟩),
  (122,⟨982,505,2941,[]⟩),
  (123,⟨979,508,2974,[]⟩),
  (124,⟨976,505,3006,[]⟩),
  (125,⟨973,509,3039,[]⟩),
  (126,⟨970,512,3071,[]⟩),
  (127,⟨967,524,3104,[]⟩),
  (128,⟨965,524,3136,[]⟩),
  (129,⟨962,524,3169,[]⟩),
  (130,⟨960,528,3201,[]⟩),
  (131,⟨957,524,3234,[]⟩),
  (132,⟨955,527,3266,[]⟩),
  (133,⟨953,531,3299,[]⟩),
  (134,⟨950,540,3331,[]⟩),
  (135,⟨948,538,3364,[]⟩),
  (136,⟨946,541,3396,[]⟩),
  (137,⟨944,540,3429,[]⟩),
  (138,⟨942,541,3461,[]⟩),
  (139,⟨941,544,3494,[]⟩),
  (140,⟨939,547,3526,[]⟩),
  (141,⟨937,543,3559,[]⟩),
  (142,⟨935,556,3591,[]⟩),
  (143,⟨934,556,3624,[]⟩)]
 | 33=>[
  (121,⟨998,493,2965,[]⟩),
  (122,⟨994,496,2998,[]⟩),
  (123,⟨991,493,3032,[]⟩),
  (124,⟨988,496,3065,[]⟩),
  (125,⟨984,508,3099,[]⟩),
  (126,⟨981,504,3132,[]⟩),
  (127,⟨978,508,3166,[]⟩),
  (128,⟨975,512,3199,[]⟩),
  (129,⟨973,508,3233,[]⟩),
  (130,⟨970,512,3266,[]⟩),
  (131,⟨967,524,3300,[]⟩),
  (132,⟨965,524,3333,[]⟩),
  (133,⟨962,524,3367,[]⟩),
  (134,⟨960,527,3400,[]⟩),
  (135,⟨957,524,3434,[]⟩),
  (136,⟨955,534,3467,[]⟩),
  (137,⟨953,537,3501,[]⟩),
  (138,⟨951,539,3534,[]⟩),
  (139,⟨949,539,3568,[]⟩)]
 | 34=>[
  (125,⟨997,493,3157,[]⟩),
  (126,⟨993,496,3191,[]⟩),
  (127,⟨990,493,3226,[]⟩),
  (128,⟨987,497,3260,[]⟩),
  (129,⟨984,508,3295,[]⟩),
  (130,⟨981,504,3329,[]⟩),
  (131,⟨978,508,3364,[]⟩),
  (132,⟨975,512,3398,[]⟩),
  (133,⟨972,508,3433,[]⟩),
  (134,⟨970,512,3467,[]⟩),
  (135,⟨967,523,3502,[]⟩)]
 | 35=>[
  (128,⟨999,497,3319,[]⟩),
  (129,⟨995,493,3355,[]⟩),
  (130,⟨992,497,3390,[]⟩)]
 | _=>[]
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem ghk:gea 22 (geC 22)=true:=by
 decide+kernel
theorem ghl:gea 23 (geC 23)=true:=by
 decide+kernel
theorem ghm:gea 24 (geC 24)=true:=by
 decide+kernel
theorem ghn:gea 25 (geC 25)=true:=by
 decide+kernel
theorem gho:gea 26 (geC 26)=true:=by
 decide+kernel
theorem ghp:gea 27 (geC 27)=true:=by
 decide+kernel
theorem ghq:gea 28 (geC 28)=true:=by
 decide+kernel
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem ghr:gea 29 (geC 29)=true:=by
 decide+kernel
theorem ghs:gea 30 (geC 30)=true:=by
 decide+kernel
theorem ght:gea 31 (geC 31)=true:=by
 decide+kernel
theorem ghu:gea 32 (geC 32)=true:=by
 decide+kernel
theorem ghv:gea 33 (geC 33)=true:=by
 decide+kernel
theorem ghw:gea 34 (geC 34)=true:=by
 decide+kernel
theorem ghx:gea 35 (geC 35)=true:=by
 decide+kernel
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem ghy:gea 36 (geC 36)=true:=by
 decide+kernel
theorem ghz:gea 37 (geC 37)=true:=by
 decide+kernel
theorem ghA:gea 38 (geC 38)=true:=by
 decide+kernel
theorem ghB:gea 39 (geC 39)=true:=by
 decide+kernel
theorem ghC:gea 40 (geC 40)=true:=by
 decide+kernel
theorem ghD:gea 41 (geC 41)=true:=by
 decide+kernel
theorem ghE:gea 42 (geC 42)=true:=by
 decide+kernel
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem ghF:gea 43 (geC 43)=true:=by
 decide+kernel
theorem ghG:gea 44 (geC 44)=true:=by
 decide+kernel
theorem ghH:gea 45 (geC 45)=true:=by
 decide+kernel
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem gg6:gea 1 (geC 1)=true:=by
 decide+kernel
theorem gg7:gea 2 (geC 2)=true:=by
 decide+kernel
theorem gg8:gea 3 (geC 3)=true:=by
 decide+kernel
theorem gg9:gea 4 (geC 4)=true:=by
 decide+kernel
theorem gha:gea 5 (geC 5)=true:=by
 decide+kernel
theorem ghb:gea 6 (geC 6)=true:=by
 decide+kernel
theorem ghc:gea 7 (geC 7)=true:=by
 decide+kernel
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem ghN:gea 8 (geC 8)=true:=by
 decide+kernel
theorem ghO:gea 9 (geC 9)=true:=by
 decide+kernel
theorem ghI:gea 10 (geC 10)=true:=by
 decide+kernel
theorem ghJ:gea 11 (geC 11)=true:=by
 decide+kernel
theorem ghK:gea 12 (geC 12)=true:=by
 decide+kernel
theorem ghL:gea 13 (geC 13)=true:=by
 decide+kernel
theorem ghM:gea 14 (geC 14)=true:=by
 decide+kernel
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem ghd:gea 15 (geC 15)=true:=by
 decide+kernel
theorem ghe:gea 16 (geC 16)=true:=by
 decide+kernel
theorem ghf:gea 17 (geC 17)=true:=by
 decide+kernel
theorem ghg:gea 18 (geC 18)=true:=by
 decide+kernel
theorem ghh:gea 19 (geC 19)=true:=by
 decide+kernel
theorem ghi:gea 20 (geC 20)=true:=by
 decide+kernel
theorem ghj:gea 21 (geC 21)=true:=by
 decide+kernel
end ahk.Shift.gd7
end
section
namespace ahk.Shift.gd7
theorem gif{n:ℕ}(hn:1≤n)(hh:n≤45):
  gea n (geC n)=true:=by
 interval_cases n
 · exact gg6
 · exact gg7
 · exact gg8
 · exact gg9
 · exact gha
 · exact ghb
 · exact ghc
 · exact ghN
 · exact ghO
 · exact ghI
 · exact ghJ
 · exact ghK
 · exact ghL
 · exact ghM
 · exact ghd
 · exact ghe
 · exact ghf
 · exact ghg
 · exact ghh
 · exact ghi
 · exact ghj
 · exact ghk
 · exact ghl
 · exact ghm
 · exact ghn
 · exact gho
 · exact ghp
 · exact ghq
 · exact ghr
 · exact ghs
 · exact ght
 · exact ghu
 · exact ghv
 · exact ghw
 · exact ghx
 · exact ghy
 · exact ghz
 · exact ghA
 · exact ghB
 · exact ghC
 · exact ghD
 · exact ghE
 · exact ghF
 · exact ghG
 · exact ghH
theorem gig:gdc:=by
 intro M n hn hm h
 have ht:n≤45:=by omega
 apply gee hn hm
 apply gel hm _ (gif hn ht)
 unfold gek
 omega
end ahk.Shift.gd7
end
section
/-! The projected graph argument from LowBridge20.room and .trial, using the
    global J estimate to keep the graph cut small even for a wide first axis. -/
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
open m7j
open ahk.Shift
namespace h5m
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
variable{b:ℕ}{law:af2}
variable(q:h5m g w t Γ h P r ρ)
include q
theorem uaq(hv:dim (ggH P)=3)(p:baC P F d)(hb:1≤bbg F)
  (hJ:ggq P≤4*(4000000/88024)*(1200-r.G/2)):
  0<hDJ P∧hDJ P≤24000∧r.G≤3400 ∧
  (bbh F:ℚ)*ggq P≤570000000∧bbf F<bb9 ∧
  r.N*f8Q.scale+(Flow.m7n r.G+(hDJ P/gc6.c θ)^2)≤Γ.card:=by
 have hd:0≤r.G:=(hDI q.parent).trans q.size.le
 have hn:=(div_nonneg hd (show 0≤(2:ℚ) by norm_num)).trans q.front
 have hu:r.G≤2920:=by linarith only[q.left,q.front]
 have hi:0<hDJ P:=by
  have h₁:0<2*θ-θ^2:=by norm_num[θ]
  have h₂:(0:ℚ)<d:=by exact_mod_cast p.pos
  have h₃:(0:ℚ)<bbg F:=by exact_mod_cast hb
  exact(mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.aRU q.parent.prime q.parent.size hv)
 have hm:hDJ P≤16*r.H:=by
  linarith only[q.first,hd,mul_le_mul_of_nonneg_right q.base (sub_nonneg.mpr q.front)]
 have hh:hDJ P≤24000:=by linarith only[hm,q.left]
 refine⟨hi,hh,hu.trans (by norm_num),?_,?_,?_⟩
 · have hw:(bbh F:ℚ)≤r.G/θ:=
    (ggw q.parent.size p).trans (ggr p q.parent.size q.size.le)
   have hj:0≤ggq P:=by
    apply le_trans _ (p.h5y q.parent.prime q.parent.size hv)
    norm_num[θ]
    positivity
   apply(mul_le_mul hw hJ hj (div_nonneg hd Dual.slope.pos.le)).trans
   norm_num[θ]
   linarith only[sq_nonneg (r.G-1200)]
 · have hp:=p.h5y q.parent.prime q.parent.size hv
   have ha:(bbf F:ℚ)≤(d:ℚ)*bbf F:=le_mul_of_one_le_left
    (Nat.cast_nonneg _) (by exact_mod_cast p.pos)
   norm_num[θ] at hp
   have hnat:(bbf F:ℚ)<(2130706433:ℚ):=by linarith only[ha,hp,q.second]
   unfold bb9
   exact_mod_cast hnat
 apply le_trans _ q.aK5
 have hs:=mul_le_mul hh hm hi.le (show(0:ℚ)≤24000 by decide)
 have he:=mul_le_mul hu (show r.G≤2*r.H by linarith only[q.front]) hd
  (show(0:ℚ)≤2920 by decide)
 norm_num[Flow.m7n,gc6.c,θ]
 linarith only[hs,he,hn]
theorem uar(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  {b:Phase}(hc:2*max (59883+(b.L₀:ℚ)) ((513+b.L₀)/θ)≤b.L₂)(ht:gdb b h)
  (hh:h≤1144)(hx:1≤bbh F)(hJ:ggq P≤4*(4000000/88024)*(1200-r.G/2)):
  ∃Γ',ggo b (aqL r P) P F d Γ'∧(r.G≤50→t8C P F r.G Γ')∧(r.G≤45→ ggm P F r.G Γ'):=by
 obtain⟨hi,hu,hg,hw,ha,he⟩:=q.uaq hv p hb hJ
 obtain⟨f,a,l,hf⟩:=m7s q.parent
 obtain⟨Γ',hs,hr,hl⟩:=m7m q.parent hf (m7u hf p hb) hi hu q.data ht q.subset
 refine⟨Γ',⟨q.parent,hv,p,hx,hb,q.size,(m68 _ _).symm,(m7x _ _).symm,
  (m7x r P).le.trans q.second,.inr ?_,?_⟩,?_,?_⟩
 · change r.N*f8Q.scale+Flow.m7n r.G≤Γ'.card
   linarith only[he,hl]
 · intro k u l fare
   exact m7r p q.parent hv hx ha hb q.size hg q.second hw hn
    q.data ht hc (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr fare
 · intro hsmall
   exact gd6.uniform.graph p q.parent hv hx ha hb q.size hsmall q.second hw hn
    q.data ht (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr
 intro hsmall
 exact gd7.gig.graph p q.parent hv hx ha hb q.size hsmall hh
  q.second hw hn q.data ht (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr
theorem nkN(pc:aAy.kRC.aEg b law)(hρ:ρ≤(b:ℚ)/88024)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)
  (hproper:1≤bbi F∨2≤bbh F)
  (hJ:ggq P≤4*(4000000/88024)*(1200-r.G/2)):
  aAy.kRC.Profile law r:=by
 have hx:1≤bbh F:=by have:=p.xy;omega
 obtain⟨Γ',v,hpaid,hnarrow⟩:=q.uar hv p hb hn balance (arY hl hh) hh hx hJ
 have hp:=v.proper hproper
 unfold srW at hp
 rw[m68] at hp
 apply aAy.kRC.Profile.t86 pc hρ ((hDI q.parent).trans q.size.le)
  q.front q.nonneg q.first _ hp
 · intro hg
   have he:=t8C.aav v (hpaid hg)
   rw[m68] at he
   exact he
 · intro hg
   have he:=ggm.aav v (hnarrow hg)
   rw[m68] at he
   exact he
 apply le_trans _ (p.aRU q.parent.prime q.parent.size hv)
 norm_num[θ]
 positivity
end h5m
end ahk.Certificate.a9e.Section
end
end
section
/-! The near-window k=12 branch. It consumes the new full-grade cap and keeps
    the existing distant-window theorems independent of the new clock. -/
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.Flow ahk.Dual a9c
open scoped Classical
namespace a9c.aAy.kRC
structure hJL(law:af2) (P:Ideal R) (r:Entry):Prop where
 gbX:Profile law r
 full:m8z .full P
 minimum:2≤r.G
 major:∃F d,baC P F d∧((bbi F=0∧1≤r.G) ∨
  (ggn P F∧0<bbi F∧(2≤bbi F∨4≤bbh F)))
variable{C:ℕ}{N:Net Ω (Fin 5)}{i j:Bin}{ak5:f8P}
 {E ρ:ℚ}{g:a5j}{w:K}{t:Finset K}
 {e:Entry}{c:Children N C i j}
 {u:Batch c g w t E e}{P:Ideal R}{sc:gil.Score}{s:Script}
theorem hJL.nks(z:hJL ak5.ag9.law P e)
  (v:hGj u ak5 P ρ):m8A ak5.ag9.law e:=by
 obtain⟨F,d,q,⟨hy,hh⟩|⟨hn,hy,hb⟩⟩:=z.major
 · exact v.rQl q hy hh
 obtain⟨Q,U,D,a,ha⟩:=hn hy
 exact v.high q a ha hb
theorem hJL.kRt(z:hJL ak5.ag9.law P e)(hw:kSb ak5.ag9 sc s)
  (h:gil.f8O ak5.ag9 e)(hc:Section.idn ak5 (Section.hEJ e .full))
  (v:hGj u ak5 P ρ):gil.gij sc (Section.hEJ e .full) e.G:=
 kRC.kRt h z.gbX hc (z.nks v) z.minimum hw
end a9c.aAy.kRC
namespace Section.gin
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
variable{b:ℕ}{law:af2}
variable(q:gin g w t Γ h P r)
include q
end Section.gin
end ahk.Certificate.a9e
end
end
section
/-! Adapt the invariant-sheet argument of RevisedCatalog.Incident.large and
    FarePoint7112.Tariff.Large.bill to the near clock. -/
noncomputable section
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.Flow ahk.Dual
open scoped Classical
variable{C:ℕ}{N:Net Ω (Fin 5)}{i j:Bin}{p:f8P}
 {E ρ:ℚ}{g:a5j}{w:K}{t:Finset K}
 {e:Dual.Entry}{c:Children N C i j}
 {u:Batch c g w t E e}{P:Ideal R}
def aAy.kRF.m8A(law:af2)(r:Entry):Prop:=
 ∀x≥r.G, ∀z≥1,1+val 119700000*x≤(2*z-1)^2 →
  hEQ.gaY law r (fun t=>gbs x t z)
theorem hGj.aaS(v:hGj u p P ρ)(fg:rP4 P)
  (hdeg:a7k P=e.G):aAy.kRF.m8A p.ag9.law e:=by
 obtain⟨F,Q,U,D,d,a,b,q,hp,hz,hn⟩:=fg
 have ht:=q.rQn v.parent.prime v.parent.size v.parent.dGM hp hz hn
 have hG:=hdeg.symm.trans (q.rQj v.parent.size)
 rw[q.degree_one v.parent.prime v.parent.size hp hz hn,Nat.cast_one,one_mul] at ht
 rw[Plane.gbc,q.degree_one v.parent.prime v.parent.size hp hz hn,Nat.cast_one,one_mul] at hG
 intro x hx z hz' hz''
 have h₀ (r:ℚ):0<gbs x r z:=
  (gbA (v.pos.trans_le hx) r).trans_le ((le_max_left _ _).trans (le_max_left _ _))
 apply v.screen _ (fun r _=>h₀ r)
 intro J hj h r hr π
 have r₀:=π.hHo q.prime (v.aCG J hj q.mem) q.free hp.vertical
 have h₁:=(mul_le_mul_of_nonneg_right (hHm π.prime π.size π.dGM true) hr.2.1.le).trans
  (v.count _ hj h _ hr)
 exact hEk.hHP (rQI (e:=e) r₀ (by exact_mod_cast q.xy)
  (by exact_mod_cast hp.vertical) hr.2.1 (rQo v.parent.size) (by linarith only[ht])
  hG h₁ hx hz' hz'') (mul_pos (val_pos (by decide)) (h₀ r)) (by linarith only[v.base])
namespace aAy.kRF
def m8w(p:af2)(w:Span)(g v:ℕ):=
 hEQ.project p (hEQ.hEc w) (af2.inv g (hEQ.hEc w) v) w.H
theorem m8A.aav{p:af2}{w:Span}{g v:ℕ}(u:m8A p e)
  (hp:0<p.tax.C)(hn:0≤e.N)(hq:0≤e.Q)(hw:val w.start≤e.t)
  (hc:0<w.H)(hh:e.H≤val w.H)(hg:e.G≤val g)(hx:0<val g)
  (hv:(unit+gch 119700000 g)*unit≤v^2):
  val (m8w p w g v)*e.N≤e.Q:=by
 have hs:1+val 119700000*val g≤val v^2:=
  Step.gbD (a:=⟨g,v,0⟩) (decide_eq_true hv)
 have h₀:=gbU v
 have h₁:1≤val v:=by
  have hh:=mul_nonneg (gcn 119700000) hx.le
  nlinarith only[hh,hs,gcn v]
 have h₂:1≤val (offset v):=by linarith only[h₀,h₁]
 have h₃:=hs.trans (pow_le_pow_left₀ (gcn v)
  (show val v≤2*val (offset v)-1 by linarith only[h₀]) 2)
 apply(u _ hg _ h₂ h₃).aav hp hn hq hw hc hh
 intro ha
 have hr:0<hEQ.hEc w:=
  Nat.pos_of_ne_zero fun h=>ha.2.1.ne' (by rw[h,val_zero])
 refine⟨?_,gbt g v hr⟩
 exact(gbA hx _).trans_le ((le_max_left _ _).trans (le_max_left _ _))
end aAy.kRF
end ahk.Certificate.a9e.a9c
end
end
end
section
section
/-! Tight-step version of the singular estimate of RevisedGuide. The endpoint is
    65001/4, including a single exceptional derivative in each visible curve. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.baE.gip
section
open abk.Geometry MvPolynomial Finset Flow baw
open baw.baA (mixed)
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{M:bbU}
variable{J:Ideal lI2}{g:a5j}{s:K}{t Γ:Finset K}{F:R}
theorem vuJ(hw:1≤w)(hd:w≤d)(hF:Bound H d w ![0,0])
  (hp:J.IsPrime)(hn:dim J=1)(hg:Agreement g s t h)(hh:h≤1861)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))≠0):
  mass (jets g s) Γ 1 J≤65000*mixed J [d3a d w]:=by
 have he:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0:=
  fun z hz=>(rTE _).mpr (hb z hz)
 have hc:=rTC hz he
 have hq:=rTF hF hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 obtain⟨A,hA,ha⟩:=rTW hq.rT1
 choose G hG hg' using fun i=>rTW (hq.rT2 i)
 have hh':Coverage J fzd (2*d) (2*w) (fun _=>0):=
  Coverage.rTS hq.positive (hq.positive.trans hq.range) (fun i=>Fin.elim0 i)
 have hu:=hh'.akA hq.range hA (fun i _=>hG i)
 rw[←pow_one (65000:ℚ)]
 refine hu.svl hg hh hs ?_ ?_ (rTL hg hs) hp le_rfl hn
 · intro z hz i hi
   rw[rTK,rTK,hg',ha];exact hc z hz i hi
 intro z hz
 rw[rTK,ha];exact he z hz
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
variable{H:Raw}{d w h:ℕ}{J:Ideal lI2}
variable{g:a5j}{s:K}{t Γ:Finset K}{f:lI2}
theorem vuK(hw:1≤w)(hd:w≤d)(hf:bb4 H=pxe f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=1)(hm:f∈J)
  (hg:Agreement g s t h)(hh:h≤1861)(hs:Γ⊆t)
  (hv:∀z∈Γ,ajR f (jets g s z)):
  mass (jets g s) Γ 1 J≤65001*mixed J [d3a d w]:=by
 let U:=Γ.filter fun z=>jets g s z∈zeroLocus Ω J
 have hu:U⊆Γ:=filter_subset _ _
 have hu' (z:K) (hz:z∈U):jets g s z∈zeroLocus Ω J:=(mem_filter.mp hz).2
 rw[rTQ]
 change mass _ U _ _≤_
 have hd':hEW [d3a d w]:=by simpa[hEW] using rTY d w
 rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
 · rw[he,mass,sum_empty]
   exact mul_nonneg (by norm_num) (gdM hd' hn.le)
 obtain⟨i,hi,hi'⟩:=adk hm (hu' z hz) (hv z (hu hz))
 let p z:=aeval (jets g s z) (khM f (i+1))=0
 let V:=U.filter p
 let W:=U.filter fun z=> ¬p z
 have h₀:V⊆U:=filter_subset _ _
 have h₁:W⊆U:=filter_subset _ _
 have h₂:mass (jets g s) V 1 J≤mixed J [d3a d w]:=
  rTO hp hn (rTL hg (h₀.trans (hu.trans hs))) (rTY d w)
   (rTU hf hq (i+1)) hi' (fun _ hz=>(mem_filter.mp hz).2)
 obtain⟨F,hF,hb⟩:=rTV hf hq i
 have h₃:mass (jets g s) W 1 J≤65000*mixed J [d3a d w]:=by
  refine vuJ hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
  · intro z hz
    rw[hF,pxm];exact hu' z (h₁ hz) _ hi
  intro z hz
  rw[hF,rTT,pxm];exact(mem_filter.mp hz).2
 rw[rTR J _ U 1 p]
 change mass (jets g s) V 1 J+mass (jets g s) W 1 J≤_
 linarith only[h₂,h₃]
theorem vuL(hw:1≤w)(hd:w≤d)(hf:bb4 H=pxe f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)(hm:f∈J)
  (hu:pderiv 2 f∉J)(hg:Agreement g s t h)(hh:h≤1861)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hv:∀z∈Γ,ajR f (jets g s z))
  (he:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)=0):
  (Γ.card:ℚ)≤65001/4*mixed J [d3a d w,d3a d w]:=by
 obtain⟨L,hL⟩:=gds (n:=1) hp hu hn
 have hl:hEW [d3a d w]:=by simpa[hEW] using rTY d w
 have hc:∀I∈L,mass (jets g s) Γ 1 I≤65001*mixed I [d3a d w]:=by
  intro I hi
  obtain⟨hi',hj,_,hd'⟩:=hL.has I hi
  exact vuK hw hd hf hq hi' hd' (hj hm) hg hh hs hv
 obtain⟨H₁,he₁,hb₁⟩:=rTV hf hq 1
 have h₁:=qse.mp hb₁
 rw[he₁,rTz] at h₁
 have ha:=fyC baw.avW.fzd Ω d w (fun _=>0)
 have hi:(ba8 baw.avW.fzd Ω d w (fun _=>0))^4≤d3a d w:=by
  unfold d3a afH
  rw[show 2*(2*d)=4*d by omega,show 2*(2*w)=4*w by omega]
  intro u h
  exact dJ7 baw.avW.fzd h
 have hu':=hJu hl hn.le (ha.pow 4) (rTY d w) hi
 rw[hJv hl hn.le ha 4,Nat.cast_ofNat] at hu'
 have ht:=rTP hL hl rfl ha h₁ hc (by norm_num)
  (fun z hz=>afF.mpr (he z hz))
 rw[Nat.cast_one,one_mul] at ht
 linarith only[hu',ht,rTN hp hn hz]
theorem vuy(hw:1≤w)(hd:w≤d)(hf:bb4 H=pxe f)
  (hq:Bound H d w ![0,0])(hp:J.IsPrime)(hn:dim J=2)
  (he:J=Ideal.span {f})(hu:pderiv 2 f∉J)(hc:f.totalDegree<bb9)
  (hg:Agreement g s t h)(hh:h≤1861)(hs:Γ⊆t)
  (hz:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (h₀:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))=0):
  (Γ.card:ℚ)≤65001/4*mixed J [d3a d w,d3a d w]+(f.totalDegree:ℚ)^2:=by
 let p z:=ajR f (jets g s z)
 let U:=Γ.filter p
 let W:=Γ.filter fun z=> ¬p z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hF:f∈J:=by rw[he];exact Ideal.mem_span_singleton_self _
 have hu':∀z∈U,aeval (jets g s z) (pderiv 2 f)=0:=by
  intro z hz
  have hm:=h₀ z (hU hz)
  rw[hf,show pderiv 2 (pxe f)=pxe (pderiv 2 f) from pderiv_rename nsx 2 f,
   pxm] at hm
  exact hm
 have h₁:=vuL hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
  (fun z h=>hz z (hU h)) (fun z h=>(mem_filter.mp h).2) hu'
 have h₂:=rTG hp hn he hu hc hg (hW.trans hs) (fun z h=>(mem_filter.mp h).2)
 refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
 exact_mod_cast (card_filter_add_card_filter_not p).symm
end
end ahk.Geo.baE.gip
end
end
section
/-! A graph count independent of any particular column width. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.baE
section
open abk.Geometry baw baw.baA Flow ahk.Dual
open ahk.Height ahk.Plane ahk.gc6
open scoped Classical
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:lI2}{axis:Bool}
def vuv(g u:ℚ):=
 65000^2*(4*(3/4*u*(g/a θ)^2)) +
 65000/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
 65001/4*(16*u^3/V^2)
theorem vux(hp:Parent P axis)(hv:dim (ggH P)=3)
  (p:baC P F d)(q:m7k P f i j)(hb:1≤bbg F)(hw:1≤depth f):
  srK 65000 P (2*extent f) (2*depth f) (bbh F) (bbi F) (lLg F) +
   65001/4*mixed (psN P) [d3a (extent f) (depth f),d3a (extent f) (depth f)] ≤
   vuv (a7k P) (hDJ P):=by
 have h₀:=sv2 hp hv p
 have hu:1/2≤hDJ P:=by
  have hl:(1:ℚ)≤bbg F:=by exact_mod_cast hb
  norm_num[a,θ] at h₀
  linarith only[hl,h₀]
 have hi:0<hDJ P:=lt_of_lt_of_le (by norm_num) hu
 have hg:0≤a7k P:=((Nat.cast_nonneg _).trans
  (Dual.slope.gdq (Nat.cast_le.mpr p.xy))).trans (p.hJt hp.size)
 have hD:=diagonal hp hv p
 have hC:=swG hp hv p q hi
 have hS:=ss6 q hi hw
 unfold srK extent
 unfold extent at hC
 exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
  ((div_le_iff₀' (show(0:ℚ)<4 by norm_num)).mp hD) (by positivity))
  (mul_le_mul_of_nonneg_left hC (by positivity)))
  (mul_le_mul_of_nonneg_left hS (by positivity))
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:a5j}{s:K}
variable{d w j h:ℕ}{H:Raw}{c:Phase}
theorem vuw(hh:h≤1861)(hx₀:bbh F<bb9)(hp:Parent P false)(hd:dim (ggH P)=3)
  (q:baC P F j)(hy:1≤bbi F)(hb:1≤bbg F)
  (p:Graph P H)(l:Lift F H)(hi:0<hDJ P)(hl:hDJ P≤24000)
  (hg:Geo.gc8 g s t h)(ht:nku h)
  (hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤vuv (a7k P) (hDJ P) +
   (Flow.m7n (a7k P)+(hDJ P/gc6.c θ)^2):=by
 obtain⟨f,i,k,A,r,he⟩:=suk hp p
 have hx:=m7u r q hb
 have hw:=pxb hx
 have hc:f.totalDegree<bb9:=by
  apply Nat.cast_lt (α:=ℚ) |>.mp
  exact(m7t r hi).trans_lt ((div_le_div_of_nonneg_right hl (gc6.hGw Dual.slope).le).trans_lt
   (by norm_num[θ,gc6.c,bb9]))
 have hu:=(sxl r hx hc).1
 have ha:=sxn r he hw hu
 let test z:=aeval (point g s z) (pderiv 2 (bb4 A))=0
 let U:=Γ.filter test
 let V:=Γ.filter (fun z=> ¬test z)
 have hU:U⊆Γ:=filter_subset _ _
 have hV:V⊆Γ:=filter_subset _ _
 have hn:∀z∈U,jets g s z∈zeroLocus Ω (psN P):=by
  intro z h m hm
  rw[←pxm]
  exact hz z (hU h) _ hm
 have h₁:=gip.vuy (J:=psN P) hw (show depth f≤extent f from le_max_right ..) he (pxA he)
  (hp.prime.comap pxe) (show dim (psN P)=2 from hp.jets)
  r.equation hu hc hg hh (hU.trans hs) hn (fun _ h=>(mem_filter.mp h).2)
 have h₂:=swr (κ₀:=65000) (.inr ⟨rfl,hh⟩) hx₀ hp hd q hy hb p l ha hg ht (hV.trans hs)
  (fun _ h=>hz _ (hV h)) (fun _ h=>(mem_filter.mp h).2)
 have h₃:=vux hp hd q r hb hw
 have h₄:=pow_le_pow_left₀ (Nat.cast_nonneg _) (m7t r hi) 2
 have h₅:=pow_le_pow_left₀ (Nat.cast_nonneg _) (sv3 hp.size q).1 2
 have h₆:(Γ.card:ℚ)=U.card+(V.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not test).symm
 rw[Flow.m7n]
 linarith only[h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (bbh F:ℚ)]
end
end ahk.Geo.baE
end
end
section
/-! Width-dependent k=13 pricing. The raw graph bound is monotone in the
    actual first index. All three scaled monomial coefficients are tested by exact
    integer comparisons, independently of the choice of width. -/
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.aAy.kRF
open ahk.Dual ahk.Geo.baE ahk.Plane ahk.gc6
def vuq(b:ℕ)(p:af2):Prop:=
 0<p.tax.g₁ ∧
 140702593959192109*b≤183923238725016000*p.tax.g₁ ∧
 28862378798684009*b^3≤0x2b9ce7395b8fcbf783e7fc000*p.tax.g₂ ∧
 1401639161*b^2≤288933668924544000*p.tax.g₃
def vuE(p:af2):Prop:=
 142138≤p.tax.L₂∧718786≤p.tax.d₁∧181016≤p.tax.d₂
def aEg(b:ℕ)(p:af2):Prop:=vuq b p∧vuE p
instance (b:ℕ) (p:af2):Decidable (vuq b p):=by unfold vuq;infer_instance
instance (p:af2):Decidable (vuE p):=by unfold vuE;infer_instance
instance (b:ℕ) (p:af2):Decidable (aEg b p):=by unfold aEg;infer_instance
noncomputable section
variable{r:Entry}{p:af2}{g u z ρ:ℚ}{b:ℕ}
def vuF:=(3*65000^2/(a θ)^2+4*65000/θ)
def vuG:=4*65001/V^2
def vuH:=4*65000*(1/(θ*c θ)+1/(2*a θ*c θ))
theorem vuq.agx(h:vuq b p):
  vuF*(4*((b:ℚ)/88024))≤val p.tax.g₁*f8Q.scale ∧
  vuG*(4*((b:ℚ)/88024))^3≤val p.tax.g₂*f8Q.scale ∧
  vuH*(4*((b:ℚ)/88024))^2≤val p.tax.g₃*f8Q.scale:=by
 rcases h with ⟨_,h₁,h₂,h₃⟩
 have c₁:=Nat.cast_le (α:=ℚ) |>.mpr h₁
 have c₂:=Nat.cast_le (α:=ℚ) |>.mpr h₂
 have c₃:=Nat.cast_le (α:=ℚ) |>.mpr h₃
 push_cast at c₁ c₂ c₃
 norm_num[vuF,vuG,vuH,θ,a,c,V,val,unit,rat,f8Q.scale]
 exact⟨by linarith only[c₁],by linarith only[c₂],by linarith only[c₃]⟩
theorem vuq.positive(h:vuq b p):0<p.tax.g₁:=h.1
theorem vuq.total(h:vuq b p)(hρ:ρ≤(b:ℚ)/88024)
  (hg:0≤g)(hu:1/2≤u)(hz:0≤z)(huz:u≤4*ρ*z):
  vuv g u≤z*p.tax.gbl g z*f8Q.scale:=by
 have h₀:=(show(0:ℚ)≤1/2 by norm_num).trans hu
 have hv:=huz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ
  (by norm_num:(0:ℚ)≤4)) hz)
 have h₁:vuv g u≤vuF*u*g^2+vuG*u^3+vuH*u^2*g:=by
  norm_num[vuv,vuF,vuG,vuH,a,c,V,θ]
  linarith only[mul_le_mul_of_nonneg_right hu (sq_nonneg g)]
 have h₂:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hv (show 0≤vuF by norm_num[vuF,a,θ])) (sq_nonneg g)
 have h₃:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hv 3)
  (show 0≤vuG by norm_num[vuG,V])
 have h₄:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hv 2) (show 0≤vuH by norm_num[vuH,a,c,θ])) hg
 obtain⟨h₅,h₆,h₇⟩:=h.agx
 unfold Tax.gbl
 linarith only[h₁,h₂,h₃,h₄,
  mul_le_mul_of_nonneg_right h₅ (mul_nonneg hz (sq_nonneg g)),
  mul_le_mul_of_nonneg_right h₆ (pow_nonneg hz 3),
  mul_le_mul_of_nonneg_right h₇ (mul_nonneg (sq_nonneg z) hg)]
def vuj(p:af2)(r:Entry):Prop:=
 0<p.tax.g₁∧ ∀x≥r.G, ∀z≥r.H-r.G/2,
  r.G/2+1/p.tax.gbl x z*r.N≤r.H
theorem vuq.pay(h:vuq b p)(hρ:ρ≤(b:ℚ)/88024)
  (hg:0<r.G)(hh:r.G/2≤r.H)(hu:1/2≤u)(hi:u≤4*ρ*(r.H-r.G/2))
  (hN:r.N*f8Q.scale≤vuv r.G u):vuj p r:=by
 refine⟨h.positive,?_⟩
 intro x hx z hz
 have h₁:=hg.trans_le hx
 have h₂:=sub_nonneg.mpr hh
 have h₃:=h₂.trans hz
 have h₄:0<p.tax.gbl x z:=by
  unfold Tax.gbl
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (val_pos h.positive) (pow_pos h₁ _))
   (mul_nonneg (gcn _) (sq_nonneg _))) (mul_nonneg (gcn _) (mul_nonneg h₁.le h₃))
 have h₅:p.tax.gbl r.G (r.H-r.G/2)≤p.tax.gbl x z:=by
  unfold Tax.gbl
  exact add_le_add (add_le_add
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hx 2) (gcn _))
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hz 2) (gcn _)))
   (mul_le_mul_of_nonneg_left (mul_le_mul hx hz h₂ h₁.le) (gcn _))
 rw[add_comm,←le_sub_iff_add_le,div_mul_eq_mul_div,one_mul,div_le_iff₀ h₄]
 apply le_trans _ (mul_le_mul_of_nonneg_left h₅ h₂)
 exact le_of_mul_le_mul_right (hN.trans (h.total hρ hg.le hu h₂ hi)) (by norm_num[f8Q.scale])
end
end ahk.Certificate.a9e.a9c.aAy.kRF
end
end
section
/-! Finite k=13 and k=14 trees with the same time, surcharge and legal-root
    conventions as the k=12 near tree. Slot 4 always uses the full degree. -/
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.aAy.kRF
open ahk.Dual ahk.Geo
def cost(p:af2)(k:ℕ)(w:Span)(l d:ℕ):=
 if k=13 then «over» unit (p.tax.gbm d (w.H-l/2)) else 0
def top(p:af2)(k:ℕ)(w:Span)(l d y:ℕ):=
 if k=14∧0<gb1 (p.tax.L₂*d) then
  min (265*unit) (gch p.tax.d₁ (gch d (w.J-l/2))+gch p.tax.d₂ y)
 else 265*unit
def bid(p:af2)(k:ℕ)(w:Span)(l d v y:ℕ):Quote×(ℕ→ℕ):=
 let u:=cost p k w l d
 let a:=p.direct w k l u w.H (top p k w l d y) (m8w p w d v)
 ({hHR.extend (a.quote p.hi) a.g l with one:=gil.m6Z l},gil.m61 10 u)
def hO8(p:af2)(k:ℕ):gil.gik where
 afq w:=min w.G (2*w.H)
 quote:=bid p k
 a7W w:=p.roots w k
def kRH(m:avX)(sc:gil.Score)(k:ℕ)(s:Script)(lo:ℕ):Bool:=
 (hO8 m.law k).run m sc s 30 (kRC.initial m lo) 0
def fits(m:avX)(sc:gil.Score)(k:ℕ)(s:Script):Bool:=
 kRH m sc k s (2*unit)
def kSb(m:avX)(sc:gil.Score)(k:ℕ)(s:Script):Prop:=
 s.kind=k∧fits m sc k s=true
instance (m:avX) (sc:gil.Score) (k:ℕ) (s:Script):Decidable (kSb m sc k s):=by
 unfold kSb;infer_instance
noncomputable section
structure Profile(p:af2) (e:Entry) (k:ℕ):Prop where
 kind:k=13∨k=14
 graph:k=13→vuj p e
 sleep:k=14→p.gaZ e
variable{p:af2}{ak5:f8P}{w:Span}{e:Entry}{m:avX}
 {k l d v y:ℕ}{sc:gil.Score}{s:Script}
theorem Profile.under(hp:Profile p e k)(hn:0≤e.N)
  (hl:val l≤e.G)(hd:e.G≤val d)(hx:0<val d)
  (hs:e.G/2≤e.H)(hh:e.H≤val w.H):
  e.G/2+val (cost p k w l d)*e.N≤e.H:=by
 unfold cost
 split
 next he=>
  obtain⟨hf,hg⟩:=hp.graph he
  exact(add_le_add le_rfl (mul_le_mul_of_nonneg_right (p.tax.gbo _ _ hf hx) hn)).trans
   (hg _ hd _ (gbj hl hs hh).2)
 simpa using hs
theorem Profile.count(hp:Profile p e k)(hn:e.N≤265)
  (hl:val l≤e.G)(hd:e.G≤val d)(hs:e.G/2≤e.J)(hj:e.J≤val w.J)
  (a7W:p.roots w k l d v y=true):e.N≤val (top p k w l d y):=by
 by_cases hk:k=14
 · simp only[af2.roots,decide_eq_true_eq] at a7W
   have hh:=(hp.sleep hk).af6 hn hd (gbj hl hs hj).2 (y:=y) (a7W.2 hk)
   simpa only[top,hk,true_and] using hh
 rw[top,if_neg (fun h=>hk h.1),gcq,Nat.cast_ofNat]
 exact hn
def Corners(m:avX)(e:Entry):Prop:=
 ∀i≤ m.n,e.t≤val (m.tick i) →
  e.G≤val (m.row i).G∧e.H≤val (m.row i).H∧e.H≤val (m.row i).C∧e.J≤val (m.row i).J
theorem gUz(h:Section.idn ak5 (Section.hEJ e .full)):Corners ak5.ag9 e:=by
 intro i hi ht
 obtain⟨hg,hh,hj,_,_,hc,_⟩:=h i hi ht
 exact⟨hg,hh,hc,hj⟩
theorem valid(h:gil.f8O m e)(hp:Profile m.law e k)
  (ho:Corners m e)(hj:m8A m.law e):
  (hO8 m.law k).Valid m (Section.hEJ e .full) e.G:=by
 have U (a:Part) (ha:gil.gik.gaT m a (Section.hEJ e .full)):
   e.G≤val ((hO8 m.law k).afq (m.aEe a)):=by
  obtain⟨hg,hh,_⟩:=ho _ ha.stop ha.after
  change e.G≤val (min _ (2*_))
  rw[val_min,gcp,Nat.cast_ofNat]
  exact le_min hg (by change e.G≤2*val (m.row a.j).H;linarith only[h.low,hh])
 refine⟨U,?_⟩
 intro a ha v y a7W
 let w:=m.aEe a
 let d:=(hO8 m.law k).top m a
 have hd:e.G≤val d:=by
  unfold d gil.gik.top
  rw[val_min]
  exact le_min ha.far (U a ha)
 have ht:13≤k:=by have:=hp.kind;omega
 have hb:e.G≤val w.G∧e.H≤val w.H∧e.H≤val w.C∧e.J≤val w.J:=
  ho _ ha.stop ha.after
 obtain⟨hg,hh,_,hr⟩:=hb
 have hx:0<val d:=lt_of_lt_of_le (by linarith only[h.degree]) hd
 have hc:0<w.H:=by
  by_contra! hc
  have hg':=h.positive.trans_le hh
  rw[Nat.eq_zero_of_le_zero hc,val_zero] at hg'
  exact lt_irrefl _ hg'
 change m.law.roots w k a.lo d v y=true at a7W
 have f:Curve m.law w (Section.hEJ e .full) k a.lo (cost m.law k w a.lo d) w.H
   (top m.law k w a.lo d y) (m8w m.law w d v):=by
  refine⟨?_,ha.aN9,hh,hp.count h.af6 ha.aN9 hd h.abu hr a7W,
   hp.under h.count ha.aN9 hd hx h.low hh,fun _=>⟨rfl,?_⟩,fun _=>⟨rfl,?_⟩⟩
  · simp only[af2.roots,decide_eq_true_eq] at a7W
    exact hj.aav h.tax h.count h.aDc ha.before hc hh hd hx (a7W.1 ht)
  · rw[if_neg (show k≠10 by omega)];exact hg
  rw[if_neg (show k≠10 by omega),if_neg (show k≠11 by omega)];exact hh
 have c:Component m.law w (Section.hEJ e .full):=
  ⟨h.count,h.af6,ha.after,h.pay,h.control,by change 0≤e.G;linarith only[h.degree],
   h.positive.le,by change 0≤e.J;linarith only[h.degree,h.abu],h.abu⟩
 exact gil.m6Y f c (by omega)
theorem nkm(h:gil.f8O m e)(hp:Profile m.law e k)(ho:Corners m e)
  (hj:m8A m.law e)(hl:val l≤e.G)(hc:kRH m sc k s l=true):
  gil.gij sc (Section.hEJ e .full) e.G:=by
 apply(valid h hp ho hj).sound _ hc
 refine⟨Nat.zero_le _,le_rfl,h.start,h.stop,hl,?_⟩
 change e.G≤val (2*(m.row m.n).C)
 rw[gcp];norm_num
 linarith only[h.low,(ho _ le_rfl h.stop).2.2.1]
theorem kRt(h:gil.f8O ak5.ag9 e)(hp:Profile ak5.ag9.law e k)
  (hc:Section.idn ak5 (Section.hEJ e .full))(hj:m8A ak5.ag9.law e)
  (hd:2≤e.G)(hw:kSb ak5.ag9 sc k s):
  gil.gij sc (Section.hEJ e .full) e.G:=
 nkm h hp (gUz hc) hj (by rw[gcq];norm_num;exact hd) hw.2
end
end ahk.Certificate.a9e.a9c.aAy.kRF
end
