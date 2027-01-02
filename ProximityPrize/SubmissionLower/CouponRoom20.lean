import ProximityPrize.SubmissionLower.TernarySupply
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option Elab.async false
section
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
/-- The prefix before j = first uses the full vertical degree. Once that many
jets have vanished, the selected columns have eliminated every power above k. -/
def d4D(K₀ k first j:ℕ):=if j<first then K₀ else k
def d37(L k j:ℕ):=L-2*j+(k-2*j)
def d4r(e d L A B a b k j:ℕ):Fin 3→ℕ:=
 ![d+4*L+e*k-(9+2*e)*j,A+a*d37 L k j,B+b*d37 L k j]
def sizes(e:ℕ)(q:baG)(i k j:ℕ):=
 d4r e (q.depth i) (d32.d35 q i) (q.left i) (q.right i) q.a q.b k j
private theorem d4E{w k j:ℕ}(hj:j≤k)(hw:2*k≤w)
  (A a e:ℕ)(he:e≤a):
  A+a*w-j*(2*a)+(k-j)*e≤A+a*d37 w k j+j*e:=by
 have h:=Nat.mul_le_mul_left (k-2*j) he
 have h':=Nat.mul_le_mul_left a (show 2*j≤w by omega)
 have h'':=Nat.mul_le_mul_right e hj
 rw[show a*(2*j)=j*(2*a) by ring] at h'
 unfold d37
 rw[Nat.mul_add a,Nat.mul_sub,show a*(2*j)=j*(2*a) by ring,
  Nat.sub_mul,show a*(k-2*j)=(k-2*j)*a by ring]
 rw[Nat.sub_mul] at h
 rw[show 2*j*e=j*e+j*e by ring] at h
 omega
private theorem size{d w k j e:ℕ}(hj:j≤k)(hd:k≤d)(hw:2*k≤w)
  (A B a b:ℕ)(den:Fin 3→ℕ)(he:e=den 0)
  (hb:∀x,den x≤divisor a b x)(x:Fin 3):
  af6 d w A B a b x-j*increment a b x+(k-j)*den x ≤
   d4r e d w A B a b k j x+j*den x:=by
 fin_cases x
 · change d+4*w-j*9+(k-j)*den 0≤d+4*w+e*k-(9+2*e)*j+j*den 0
   have h:=Nat.mul_le_mul_left e hj
   rw[←he,Nat.sub_mul,mul_comm k e,mul_comm j e,
    show(9+2*e)*j=j*9+2*(e*j) by ring]
   omega
 · exact d4E hj hw A a _ (hb 1)
 · exact d4E hj hw B b _ (hb 2)
theorem d4u{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{k K₀ p:ℕ}{cap:ℕ→ℕ}{μ:ℚ}{m:ℕ→ℕ}{u s:ℕ→ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(hp:∀z,(P z).natDegree≤K₀)
  (hh:k≤K₀)(hend:∀z,(∀i<k+1,aiS.Graph.jet D N i (P z)=0)→ P z=0)
  (bound:∀j≤k,j≤cap j∧ ∀z,(∀i<j,aiS.Graph.jet D N i (P z)=0) →
   (P z).natDegree≤cap j)
  (a b w:Fin 3→ℕ)(r:ℕ→Fin 3→ℕ)
  (hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x i,(P z).coeff i≠0→degreeOf x ((P z).coeff i)+i*a x≤b x)
  (hr:∀j≤k, ∀x,b x-j*a x+(cap j-j)*degreeOf x D≤r j x+j*degreeOf x D)
  (ha:∀j≤k,r j 1<p)
  (he:∀t∈Δ,Z₅ t 4=Z₅ t 3^p)(hy:∀t∈Δ,Y₂ t= ![Z₅ t 3,Z₅ t 0])
  (hreg:∀t∈Δ,aeval (d4o (Z₅ t)) D≠0)
  (hvan:∀j≤k, ∀z,(∀i<j,aiS.Graph.jet D N i (P z)=0)→ ∀t∈Δ,
   aiS.Graph.clear D N (cap j-j) (Polynomial.hasseDeriv j (P z)) ∈
    afE (d4o (Z₅ t)) (m j))
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hm:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*r j 0)≤u j*m j)
  (hcut:∀j≤k,aiS.aiR (r j 0) ↑(r j 1+p*r j 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  (finrank Ω (LinearMap.range P):ℚ)≤ ∑j∈Finset.range (k+1),
   ticket (r j 0) (r j 1+p*r j 2) (s j):=by
 refine aiS.Graph.d4s hD hc P hh hp hend _ ?_
 intro j hj U _ _ _ G hG hz W hW
 refine d4t (δ:=cap j-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
  (hr j hj) (ha j hj) he hy hreg ?_ hi hprice hm (hm' j hj) (hu j hj) (hl j hj)
  (hs j hj) (hcut j hj)
 · intro y
   obtain⟨z,he'⟩:=hG y
   rw[←he',Nat.add_sub_of_le (bound j hj).1]
   exact(bound j hj).2 z (by rw[he'];exact hz y)
 · intro y x i _
   obtain⟨z,he'⟩:=hG y
   rw[←he']
   exact hb _ _ _
 · intro y t ht
   obtain⟨z,he'⟩:=hG y
   rw[←he']
   exact hvan j hj z (by rw[he'];exact hz y) t ht
def charge(e d w A B a b K₀ k first p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=d4r e d (min w (d+K₀)) A B a b (d4D K₀ k first j) j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem d4B{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{e first p i τ t c n k K₀ d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)(hd3:e=degreeOf 0 den)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hcap:k≤K₀)(hd:K₀≤d)(hw:2*K₀≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤K₀)
  (hcapped:∀v,(∀j<first,aiS.Graph.jet den num j
    (project L T (min w (d+K₀)) (Q v))=0)→degreeOf 2 (Q v)≤k)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*d37 (min w (d+K₀)) (d4D K₀ k first j) j<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(d4r e d (min w (d+K₀)) A B a b (d4D K₀ k first j) j 0))≤u j*m j)
  (hend:∀v,(∀i<k+1,aiS.Graph.jet den num i (project L T (min w (d+K₀)) (Q v))=0)→project L T (min w (d+K₀)) (Q v)=0)
  (hcut:∀j≤k,let r:=d4r e d (min w (d+K₀)) A B a b (d4D K₀ k first j) j;
           aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+K₀))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤charge e d w A B a b K₀ k first p s:=by
 let P:=(project L T (min w (d+K₀))).comp Q
 have hp (v):(P v).natDegree≤K₀:=(d4y _ _ _ (Q v)).trans (hk v)
 let cap:=d4D K₀ k first
 have hh (j:ℕ) (hj:j≤k):j≤cap j∧cap j≤K₀:=by
  unfold cap d4D;split<;>omega
 have hr (j:ℕ) (hj:j≤k):j≤cap j∧ ∀v,(∀i<j,aiS.Graph.jet den num i (P v)=0) →
   (P v).natDegree≤cap j:=by
  refine⟨(hh j hj).1,?_⟩
  intro v hv
  unfold cap d4D
  split
  · exact hp v
  · exact(d4y _ _ _ (Q v)).trans (hcapped v (fun i hi=>hv i (by omega)))
 refine d4u (cap:=cap) (p:=p) (s:=s) (u:=u) (m:=m) g.akE g.cop P hp hcap hend hr (increment a b)
  (af6 d (min w (d+K₀)) A B a b) (divisor a b) (fun j=>d4r e d (min w (d+K₀)) A B a b (cap j) j)
  g.d4q g.d4w ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero,Nat.zero_add] using
    d4x (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.d4v g.d4F x l
 · intro j hj x
   exact size (hh j hj).1 ((hh j hj).2.trans hd) (by have:=(hh j hj).2;omega:2*cap j≤ min w (d+K₀)) A B a b (fun y=>degreeOf y den) hd3 g.d4q x
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+K₀:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=K₀) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero] using hjets)
 have hscale:=d4z (j:=0) (δ:=K₀) (hq v) hk' g.aGe g.root
 simp only[d4p,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.d4A (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) K₀) hM ((hj.trans hcap).trans (le_max_right _ _))
  (hfact j hj) g.akE g.aGe (((hr j hj).2 v hjets).trans (Nat.add_sub_of_le (hr j hj).1).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+K₀)) g.graph hscale
end ahk.Geo.ahm.ahl.dZv
end
end
section
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
open d32 (d35 block d74 d76 d79 d8e d77 d8b d8i)
variable{e first:ℕ}
def d49(e:ℕ)(q:baG)(i j first k:ℕ):ℕ:=
 if j≤k∧q.agE i-2*k+4≤q.depth i-k then
  min (e*first) (q.depth i-k+4*(q.agE i-2*k)+1)*(q.A-q.a*i)*(q.B-q.b*i)
 else 0
def aqm(e:ℕ)(q:baG)(i j first:ℕ):ℕ:=
 ∑k∈range (limit q i+1),d49 e q i j first k
def d4P(e:ℕ)(L T den:V₃):Prop:=
 e=degreeOf 0 den ∧
 ∀{d w j:ℕ},w+4≤d →
  ∃I:Fin (min (e*j) (d+4*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (e*j) (d+4*w+1))→Fin A→Fin B→Ω,
    den^j∣ ∑i, ∑a, ∑b,C (f i a b) *
     (MvPolynomial.X 0^(I i).1*T^(I i).2*MvPolynomial.X 1^a.val*MvPolynomial.X 2^b.val*L^(w-(I i).2)) →
    ∀i a b,f i a b=0
variable{q:baG}{i j k m A B:ℕ}{L T den num:V₃}
theorem d75(hp:d4P e L T den)(q:baG)(i j k:ℕ)(first:ℕ)(hj:0<j)(hk:k≤limit q i):
  ∃V:System,V≤bcq q i (k+1)∧d49 e q i j first k≤finrank Ω V ∧
   (∀v∈V,den^first∣(project L T (d32.d35 q i) v).coeff k→v=0):=by
 by_cases h:j≤k∧q.agE i-2*k+4≤q.depth i-k
 · obtain⟨I,hI,hf⟩:=hp.2 (j:=first) h.2
   let Φ:=block I k (q.A-q.a*i) (q.B-q.b*i)
   have hsize:d32.d35 q i=q.agE i:=by unfold d32.d35;omega
   have elim:∀f,den^first∣(project L T (d32.d35 q i) (Φ f)).coeff k→f=0:=by
    intro f hdiv
    rw[hsize,show Φ f=block I k _ _ f from rfl,d74] at hdiv
    funext z a b
    exact hf _ _ f hdiv z a b
   have hinj:Function.Injective Φ:=by
    apply(injective_iff_map_eq_zero Φ).mpr
    intro f he
    exact elim f (by rw[he,map_zero,Polynomial.coeff_zero];exact dvd_zero _)
   refine⟨LinearMap.range Φ,?_,?_,?_⟩
   · rintro _ ⟨f,rfl⟩
     apply d76
     intro z
     have:=hI z
     unfold limit baG.depth baG.agE at *
     omega
   · rw[d49,if_pos h,LinearMap.finrank_range_of_inj hinj]
     rw[Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi]
     simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
     exact le_of_eq (by ring)
   · rintro _ ⟨f,rfl⟩ hd
     rw[elim f hd,map_zero]
 refine⟨⊥,bot_le,by simp[d49,h],?_⟩
 intro v hv _
 simpa only[Submodule.mem_bot] using hv
lemma d8g(hp:d4P e L T den)(hn:den≠0)
  (num:V₃)(q:baG)(i j:ℕ)(first:ℕ)(hj:0<j)
  (N:ℕ)(hN:N≤limit q i+1):
  ∃E:System,E≤bcq q i (max j N)∧bcq q i j≤E ∧
   finrank Ω (bcq q i j) + ∑k∈range N,d49 e q i j first k≤finrank Ω E ∧
   (∀v∈E,d77 den num^first∣project L T (d32.d35 q i) v→v∈bcq q i j):=by
 induction N with
 | zero=>
  refine⟨bcq q i j,d79 q i (le_max_left ..),le_rfl, ?_,fun v hv _=>hv⟩
  simp
 | succ k ih=>
  obtain⟨E,hE,hsmall,hsize,hh⟩:=ih (by omega)
  rw[sum_range_succ]
  by_cases h:k<j
  · refine⟨E,hE.trans (d79 q i (by omega)),hsmall, ?_,hh⟩
    simpa[d49,not_le.mpr h] using hsize
  have hlow:E≤bcq q i k:=by rwa[max_eq_right (by omega:j≤k)] at hE
  obtain⟨V,hV,hgain,helim⟩:=d75 hp q i j k first hj (by omega)
  have hEV:E⊔V≤bcq q i (k+1):=
   sup_le (hlow.trans (d79 q i (Nat.le_succ k))) hV
  have finE:=Submodule.finiteDimensional_of_le hlow
  have finV:=Submodule.finiteDimensional_of_le hV
  have hd:E⊓V= ⊥ := by
   apply le_bot_iff.mp
   intro v hv
   rw[Submodule.mem_bot]
   exact helim v hv.2 (by rw[d8e (hlow hv.1)];exact dvd_zero _)
  refine⟨E⊔V,hEV.trans (d79 q i (le_max_right ..)),hsmall.trans le_sup_left,?_,?_⟩
  · have hr:=Submodule.finrank_sup_add_finrank_inf_eq E V
    rw[hd,finrank_bot,add_zero] at hr
    omega
  intro v hv hdiv
  have hdeg:degreeOf 2 v≤k:=(d8a (hEV hv)).2
  have ht:=d8i hn ((d4y ..).trans hdeg) hdiv
  obtain⟨u,hu,w,hw,rfl⟩:=Submodule.mem_sup.mp hv
  rw[map_add,Polynomial.coeff_add,d8e (hlow hu),zero_add] at ht
  have hz:=helim w hw ht
  rw[hz,add_zero] at hdiv ⊢
  exact hh u hu hdiv
lemma d8f(hp:d4P e L T den)(hn:den≠0)
  (num:V₃)(q:baG)(i j:ℕ)(first:ℕ)(hj:0<j):
  ∃E:System,E≤bin q i 0∧bcq q i j≤E ∧
   finrank Ω (bcq q i j)+aqm e q i j first≤finrank Ω E ∧
   (∀v∈E,d77 den num^first∣project L T (d32.d35 q i) v→v∈bcq q i j):=by
 obtain⟨E,hE,hsmall,hsize,hh⟩:=d8g hp hn num q i j first hj (limit q i+1) le_rfl
 exact⟨E,hE.trans inf_le_left,hsmall,hsize,hh⟩
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{P:Ideal R}{L T den num:V₃}{A B d₀ w₀ d:ℕ}{U:System}
def dZE(e:ℕ)(q:baG)(i j first:ℕ):ℚ:=aha q i j-aqm e q i j first
theorem agE(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P e L T den)(A B d₀ w₀ i j:ℕ)(first:ℕ)(hj:0<j):
  let q:=dRf F A B d₀ w₀
  let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
  ∃E:System,E≤bin q i 0 ∧
   (∀v∈E,d77 den num^first∣project L T (d32.d35 q i) v→v∈bcq q i j) ∧
   E⊓times F V= ⊥ ∧ E⊔times F V≤bin q i 0 ∧
   (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+dZE e q i j first:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 obtain⟨E,hE,_,hsize,hh⟩:=d8f hp g.akE num q i j first hj
 have finE:=Submodule.finiteDimensional_of_le hE
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(d8c l).mpr hQ,mul_left_comm ..⟩
 have h₁:E⊔times F V≤bin q i 0:=
  sup_le hE (h₀.trans (le_sup_right.trans_eq (anw q i j)))
 have h₇:E⊓times F V= ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  have hF:F∣v:=by
   obtain⟨w,_,hw⟩:=hv.2
   exact⟨w,hw.symm⟩
  have hlow:=hh v hv.1 (by rw[d32.Data.d8d g law (hE hv.1) hF];exact dvd_zero _)
  exact(le_of_eq (bcp q i j (bin q i j))) (show v∈_ from ⟨hlow,h₀ hv.2⟩)
 refine⟨E,hE,hh,h₇,h₁,?_⟩
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq E (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[h₇,finrank_bot,add_zero,bcx law.prime.ne_zero] at h₅
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 have h₈:finrank Ω V=finrank Ω (bin q (i+1) j):=bcx hw _
 have hdim:finrank Ω (bin q i 0)+finrank Ω (bin q (i+1) j)+aqm e q i j first ≤
   finrank Ω ↥(E⊔times F V)+finrank Ω (bin q i j):=by omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+dZE e q i j first
 unfold dZE aha
 linarith only[hr]
theorem d8k(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P e L T den)
  (hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i k first:ℕ)(hfirst:first≤k+1)(M:ℚ)
  (ad3:∀(S:System)[Module.Finite Ω S],S≤bbj U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈bcq (dRf F A B d₀ w₀) i (limit (dRf F A B d₀ w₀) i+1)) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (∀v:S,(∀j<first,aiS.Graph.jet den num j
     (project L T (d32.d35 (dRf F A B d₀ w₀) i) (Q v))=0)→degreeOf 2 (Q v)≤k) →
   (∀v:S,(∀j<k+1,aiS.Graph.jet den num j
     (project L T (d32.d35 (dRf F A B d₀ w₀) i) (Q v))=0) →
    project L T (d32.d35 (dRf F A B d₀ w₀) i) (Q v)=0) →
   (finrank Ω S:ℚ)≤finrank Ω (bbj U F (i+1))+M):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   dZE e (dRf F A B d₀ w₀) i (k+1) first+M:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^(k+1)) (bin q (i+1) (k+1))
 obtain⟨E,hE,hred,hd,hsub,hr⟩:=agE g law l hp A B d₀ w₀ i (k+1) first (by omega)
 let S:=(E⊔times F V)⊓bbj U F i
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have finE:=Submodule.finiteDimensional_of_le hE
 have h₁:(E⊔times F V)⊔bbj U F i≤bin q i 0:=sup_le hsub hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq (E⊔times F V) (bbj U F i)
 obtain⟨Q,hQ⟩:=take_left _ _ S hd inf_le_left
 have hshort (v:S) (hz:∀j<first,aiS.Graph.jet den num j
     (project L T (d32.d35 q i) (Q v))=0):degreeOf 2 (Q v)≤k:=
  (d8a (hred _ (hQ v).1 (aiS.Graph.factor
   (P:=project L T (d32.d35 q i) (Q v)) (j:=first) g.akE g.cop hz))).2
 have h₃:=ad3 S inf_le_right Q (fun v=>d8b _ (hE (hQ v).1))
  (fun v=>d8j law (hQ v).2) hshort (by
   intro v hz
   exact aiS.Graph.d78
    ((d4y ..).trans (hshort v (fun j hj=>hz j (hj.trans_le hfirst)))) hz)
 have hdim:finrank Ω ↥(E⊔times F V)+finrank Ω (bbj U F i) ≤
   finrank Ω (bin q i 0)+finrank Ω S:=by
  dsimp only[S]
  omega
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hc
 change (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+dZE e q i (k+1) first at hr
 change (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   dZE e q i (k+1) first+M
 linarith only[hr,hc,h₃]
end ahk.Geo.ahm.ahl.dZv
end
end
