import ProximityPrize.SubmissionLower.Substitute19
import ProximityPrize.SubmissionLower.LinearGateTariff19
import ProximityPrize.SubmissionLower.BranchArea20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
theorem ayJ.f3r(h:ayJ k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤593):aeU k R:=by
 obtain⟨F,rfl,hF⟩:=h.ayS
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤593:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,2372,1180000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':abo Fin.val (593*3) (MvPolynomial.map ν F):=
    (agO (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
end
section
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem dP4.f3y(h:dP4 φ b ι (ν Polynomial.X)
  (f3u d R) d n s)(he:afS k d)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37212)
  (hx:φ (MvPolynomial.X 3)=0):
  f3l k φ h.deriv h.num h.den:=by
 refine⟨h.awu hc' he.var hf hn hs,hc,?_,?_⟩
 · intro c
   have hd:h.deriv (af4 φ (afd E c)) =
     af4 φ (d (afd E c)):=h.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 intro i
 split
 · subst i
   exact hx
 exact h.orbit.f3x i (by omega)
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem dP4.f3z
  (g:dP4 φ b ι (ν Polynomial.X) (f3u d R) d n r.x)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)(hd:afS k d)
  (hf:∀i,ak0 ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(f3u d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hz:φ (MvPolynomial.X 3)=0)
  (hR:R∈RingHom.ker φ)(hR':aeU k R)
  (hcut:afO k (RingHom.ker φ)
   ((f3u d R).bpv d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(auo k E F H).toAlgebra
 have h:atz k F E H:=fun p=>aup p
 obtain⟨δ,hδ⟩:=auD F H
 let θ:=f3v E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.f3y hd hc hι hf hp hr.aay.2.2.1 hz
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,aeU k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (f3u d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change f3v E H _ _ (MvPolynomial.X 0)=_
  rw[f3w,ite_eq_right (by decide:(0:Fin 4)≠3)]
  change awn H g.num g.den 0=_
  rw[awn,aww,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.awf h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply axt (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
section
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:bon}{basis:f.bom}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure f3j(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.bom)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:bon)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(p₀:ℕ):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) p₀
 jets:afR f ι u d j S 2 n
 top:MvPolynomial.X 3∈P
 law:Q∈P
 sep:pderiv 2 Q∉P
 regular:∀z∈S,(f3u d Q).Regular d (j z)
 speed₁:(f3u d Q).Small B.S s
 speed₂:(f3u d Q).Small B.T v
 tangent:Tangent ((f3u d Q).differential d) P
 singular:(f3u d Q).bpv d basis ι u n r.x∈P
variable{p₀:ℕ}
theorem f3j.agB(h:f3j P T basis ι u d j n r B l s v Q p₀)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤p₀):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (dP4 φ basis ι u (f3u d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (f3u d Q).D≠0:=by
  have h₀:φ (pderiv 2 Q)≠0:=h.sep
  simpa only[f3u,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[f3A,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(p₀:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.dQk (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{p₀:ℕ}
theorem f3j.closed(h:f3j D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀)
  (ht:49584≤p₀)(hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((f3u d R).bpv d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (f3u d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply agw
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.agl.agI z hz _ h.top)
    rw[offset,hx,map_zero,sub_zero]
    exact hA h.top
  exact he i (g.orbit.f3x i (by omega))
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*v₀*L):=by
  refine g.f3z hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.top h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.top
  simp
 have hm:=hg.mass h.agl.prime h.agl.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply azi _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end
end
end aaa
end
section f3k
section
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def f3n(s v:ℕ):ℕ:=
 7770000000
theorem f3o(s v:ℕ):0<f3n s v:=by
 unfold f3n
 decide
theorem f3t(hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T i₀ n)
  (hr:r.Valid b.d)(hd:afT k d ι n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (hz:∀z∈T, ∀i:Coord,i₀< i→j₀ z i=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤593)(hR:aeU k R):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((f3n s v₀:ℚ)/(6:ℚ)^2):=by
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc₀:=hr.aay.2.2.2.1
 have ht:=hr.aay.2.2.2.2.2.1
 have hx:=hr.aay.2.2.1
 have hn:=hd.length
 intro P hP hprime hdim
 let U:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/6
 let A:=C₀*((r.agK:ℚ)/6)
 have hc':(r.c:ℚ)+1≤118040:=by exact_mod_cast (show r.c+1≤118040 by have:=hr.anE;omega)
 have ha':C₀*(49584/6)≤A:=by
  unfold A
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
   (by exact_mod_cast (show 49584≤r.agK from ht)) (by norm_num)) (by unfold C₀;positivity)
 have hent:A+C₀*(1/6)≤(f3n s v₀:ℚ)/6^2:=by
  unfold f3n A
  exact hr.avJ (l:=6)
 have hdirect:A≤(f3n s v₀:ℚ)/6^2:=le_trans (le_add_of_nonneg_right
  (by unfold C₀;positivity)) hent
 let M:=coeff (B₀.aeX E) P 2
 have hm₀:0≤M:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hU:U⊆T:=ago
 have hv (z:K) (hu:z∈U):j₀ z∈zeroLocus E P:=(agr.mp hu).2
 have h:=hj.sub hU (le_refl i₀)
 have hc:=((h.boq hl hvar (by omega:b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self R)
 rw[←agp]
 by_cases hh:Cap (load P U j₀ (fun _=>1)) 2 (A*M)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
 have he:afQ B₀ P U j₀ s v₀ 6 C₀ 49584:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀=>
   hh (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
 have htop (i:Coord) (hi':i₀< i):MvPolynomial.X i∈P:=by
  apply he.contains (hs.avy _) (t:=1) (by decide)
  · rw[totalDegree_X];omega
  intro z hu
  rw[afF,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
 have h₃:=htop 3 hi
 have ha₂:active R 2:=fun a ha'=>(ha _ ha').trans (by omega)
 have hi₂:i₀=2:=by
  by_contra hne
  have hh':i₀<2:=by omega
  have hm':=Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
   (by simp[active])
  obtain⟨F,hf⟩:=Ideal.mem_span_singleton.mp hm'
  have hh'':=congrArg (pderiv 2) hf
  rw[pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
 subst i₀
 have hsep:pderiv 2 R∉P:=fun h'=>
  afh (aoT (hl.agv.trans_lt (by omega:b₀<2130706433)) hvar)
   (Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ h' (acB ha₂))
 let S:=U.filter (fun z=>eval (j₀ z) (pderiv 2 R)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hcap:Cap (load P S j₀ (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':afQ B₀ P S j₀ s v₀ 6 C₀ 49584:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀=>
    h' (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have hj':=h.sub hS le_rfl
  have hreg (z:K) (hu:z∈S):(f3u d R).Regular d (j₀ z):=by
   have hm':eval (j₀ z) R=0:=by
    rw[←aeval_eq_eval];exact hv z (hS hu) _ hbase
   have heq:an8 2 (j₀ z)=j₀ z:=by
    funext i
    unfold an8
    split
    · rfl
    exact(hz _ (hU (hS hu)) _ (by omega)).symm
   have ha':=(hj'.aeW z hu).regular ha hm' (mem_filter.mp hu).2
   rwa[heq] at ha'
  have h₁:(f3u d R).Small B₀.S s:=by
   rw[hs.first];exact hl.first hs.agv hb
  have h₂:(f3u d R).Small B₀.T v₀:=by
   rw[hs.second];exact hl.second hw
  have htan:=Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
  obtain⟨κ',hι⟩:=hd.inclusion
  have amP:6*v₀≤B₀.a:=hs.vertical.trans hm.agE.flat.le
  have hneq:(f3u d R).bpv d b ι (ν Polynomial.X) n r.x∉P:=by
   intro hsing
   have hg:f3j P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584:=
    ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
   refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index (by decide)
    (by decide) hs.second ?_ hs.vertical hR
    (af8 hbase hR hm.prime (aCv hm.prime (ha.silent (by decide))) h₃
     (Or.inl (Plane.f3B k)))
   intro i
   rw[hs.first,mul_one]
   exact amP
  apply hneq
  have agl:afQ B₀ P S j₀ s v₀ 6 C₀ r.agK:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
  exact agl.ajH hr (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hsep
  (hl.allowed hs hb hw) (a:=A) hcap
 exact af5 he' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)
theorem Model.f3s
  (hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:afT k d ι n)(hR:aeU k R)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤593):
  (T.card:ℚ)≤((f3n s v₀:ℚ)/(6:ℚ)^2)*mixed B₀.a B₀.b b₀ u₀ 1 3:=by
 have hn:=hd.length
 have h₀:=aCl hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hc:=hr.aay.2.2.2.1
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.aeS R T (an8 i₀ ∘ j₀) (fun _=>1)
   (((f3n s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.agE.toStandard,?_,?_,?_,?_,by have:=f3o s v₀;positivity,by positivity⟩
  · intro z hz
    rw[afF,aeval_eq_eval,Function.comp_apply,aoh (aca.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · exact f3t hm h₀ hr hd hvar ha hi
     (by intro z _ i hi';simp[an8,hi'.not_ge]) hs hb hw hdeg hR
  simpa only[Nat.cast_ofNat] using h₀.boq hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X 3∈B₀.frame E 1 3:=by
  rw[B₀.azZ,hs.first,hs.second]
  exact⟨abo.var _,abo.var _⟩
 have hh:=hm.aCA hscene (aCv hm.prime (ha.silent hi)) hf
 simpa[an8,hi.not_ge] using hh
end aae
end aaa
end
end
end f3k
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def f3q(b u:ℚ)(s v:ℕ):=
 (f3n s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4
theorem TypeCap.f3m
  (hc:TypeCap R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:afT k d ι n)(h₀:aeU k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)
  (hb:b₀≤y)(hdeg:y≤593)(hs:2*(y-1)≤ s)
  (hv:2*u₀-1≤v₀)(hw:v₀<s):
  (T.card:ℚ)≤f3q y u₀ s v₀:=by
 obtain⟨i,hi,ha⟩:=hc.aB7
 have hi':=hc.aCK hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 let B₀:=aox (6*s) v₀ (by omega) (by omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:af0 B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 have hl:=(hc.model hR).f3s hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
 refine hl.trans ?_
 change ((f3n s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3≤_
 unfold mixed f3q
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 linarith only[mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (f3n s v₀):(0:ℚ)≤_)]
end aae
end aaa
end
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
theorem Incidence.f3p(h:Incidence f y H b u T)(g:bGa k f y)
  (hpoly:ayJ k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(hb:b≤ m)(hm:m≤593)
  (hw:2*u-1<2*(m-1)):
  (T.card:ℚ)≤f3q m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)):=
 h.toTypeCap.f3m (g.afc h.inside) g.afn g.properties
  (hpoly.f3r hq (h.degree.le.trans (hb.trans hm)))
  h.nonempty h.afN hu h₀ hb hm le_rfl le_rfl hw
end aaa.aeP
end
end
section
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.bom}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:bon}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem f3d[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:afT k d ι n)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.aeS R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤14)(hv:0<v₀)(hv':v₀≤3)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:aeU k R)
  (h₁:aBn s v₀≤e)
  (h₂:pderiv 2 (pderiv 3 R)≠0→3≤v₀→aBR s v₀≤e):
  (T.card:ℚ)≤573680000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=aBs hm.law hv hv' hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[afF,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.azc]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→aBR s v₀≤e:=by
  rw[G.azc] at h₂
  exact h₂
 have hg:=Graph.f3a hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb hs (by omega) hh ha hshort h₁ hh'
 have hc:=hm.aCb hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end aae.Model
end aaa
end
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
theorem f3d(g:bGa k f y)(hF:aeU k H)(hu:u=v+2)
  (hs:m≤14)(hv:0<v)(hv':v≤3)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:aBn m v≤A)
  (h₂:pderiv 2 (pderiv 3 H)≠0→3≤v→aBR m v≤A):
  (T.card:ℚ)≤573680000000000*A+ajF b u:=by
 subst u
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 rw[ajF,←hg.dWd]
 exact(h.model hg.toRoom).f3d g.properties (g.afc h.inside)
  g.afn (h.dWf g.toMidSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂
end Full
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H:MvPolynomial Coord E}{b u m n:ℕ}
 {f:Family}{T:Finset K}{y:K→ Coord→E}
def dNi:ℕ:=1000000000000
def nco(x d:ℕ):=(x+d-1)/d
theorem nco.mul(x d:ℕ)(hd:0<d):x≤d*nco x d:=by
 have hh:=Nat.mod_lt (x+d-1) hd
 have he:=Nat.mod_add_div (x+d-1) d
 unfold nco
 omega
/-- Cost at the factor's own degree, as in Piece18. -/
def ncl(b u:ℕ):=
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 nco (7770000000*((2*m-u)*v^2+2*u*v*(2*s-v))) (4*dNi)
theorem ncl.sound(b u:ℕ):
  f3q (max b (u+1):ℕ) u (2*(max b (u+1)-1)) (2*u-1) ≤
   ((dNi*ncl b u:ℕ):ℚ):=by
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 have h₁:u≤2*m:=by unfold m;omega
 have h₂:v≤2*s:=by unfold v s m;omega
 have hx:7770000000*((2*m-u)*v^2+2*u*v*(2*s-v))≤4*dNi*ncl b u:=
  nco.mul _ _ (by decide)
 have hx':=(Nat.cast_le (α:=ℚ)).mpr hx
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul (2*u*v),Nat.cast_sub h₂] at hx'
 push_cast at hx'
 rw[Nat.cast_mul]
 change f3q m u s v≤_
 unfold f3q f3n
 rw[Nat.cast_ofNat]
 linarith only[hx']
theorem Incidence.ndt(h:Incidence f y H b u T)(g:bGa k f y)
  (hp:ayJ k m H)(hm:m≤1100000000)(hu:0<u)
  (hi:3∉H.vars)(hb:b≤335)(hw:u≤145):
  T.card≤dNi*ncl b u:=by
 have ht:=h.f3p g hp hm hu hi (le_max_left b (u+1)) (by omega) (by omega)
 exact Nat.cast_le.mp (ht.trans (ncl.sound ..))
private theorem ndv(hu:0<u)(hw:u≤145):
  f3q 335 u 668 (2*u-1)≤((dNi*(1763*u):ℕ):ℚ):=by
 have h₀:1≤(u:ℚ):=by exact_mod_cast hu
 have h₁:(u:ℚ)≤145:=by exact_mod_cast hw
 have h₂:=mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₀)
 have h₃:=mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℚ) u) (sub_nonneg.mpr h₁))
  (show(0:ℚ)≤8031-12*(145+u) by linarith only[h₁])
 unfold f3q f3n dNi
 rw[Nat.cast_sub (show 1≤2*u by omega)]
 push_cast
 linarith only[h₀,h₂,h₃]
/-- A single linear tariff for every projected component. -/
theorem Incidence.ndu(h:Incidence f y H b u T)(g:bGa k f y)
  (hp:ayJ k m H)(hm:m≤1100000000)(hu:0<u)
  (hi:3∉H.vars)(hb:b≤335)(hw:u≤145):
  T.card≤dNi*(1763*u):=by
 have ht:=h.f3p g hp hm hu hi hb (by decide) (by omega)
 exact Nat.cast_le.mp (ht.trans (ndv hu hw))
def ndw(b u:ℕ):=max (b-1) (u-2)
/-- Graph tariffs use the original derivative test, including the exceptional
    second bound only when the index is five. -/
def dL1(b u n:ℕ):Prop:=
 b≤15∧u≤5 ∧
 573680000000000*aBn (ndw b u) (↑(u-2:ℕ))+ajF b u≤((dNi*n:ℕ):ℚ) ∧
 (u=5→573680000000000*aBR (ndw b u) (↑(u-2:ℕ))+ajF b u≤((dNi*n:ℕ):ℚ))
instance:Decidable (dL1 b u n):=by unfold dL1;infer_instance
theorem Full.dL1(h:Full f y H b u T)(g:bGa k f y)
  (hp:ayJ k m H)(hm:m≤1100000000)(hc:dL1 b u n):
  T.card≤dNi*n:=by
 have hl:=h.low
 obtain⟨hb,hu,h₁,h₂⟩:=hc
 have hf:=hp.f3r hm (h.degree.le.trans (by omega))
 let A:=(((dNi*n:ℕ):ℚ)-ajF b u)/573680000000000
 have ha:aBn (ndw b u) (↑(u-2:ℕ))≤A:=by unfold A;linarith only[h₁]
 have hq (hd:pderiv 2 (pderiv 3 H)≠0) (hv:3≤u-2):
   aBR (ndw b u) (↑(u-2:ℕ))≤A:=by
  unfold A
  linarith only[h₂ (show u=5 by omega)]
 have ht:=h.f3d g hf (show u=u-2+2 by omega)
  (show ndw b u≤14 by unfold ndw;omega)
  (by omega) (by omega) (by unfold ndw;omega) (le_max_right ..) ha hq
 exact(Nat.cast_le (α:=ℚ)).mp (ht.trans_eq (by unfold A;ring))
theorem dL1.origin(hb:0<b)(ho:(u=3∧b≤12)∨(u=4∧b≤5)):
  dL1 b u (3130*u):=by
 rcases ho with ⟨rfl,h⟩|⟨rfl,h⟩<;>interval_cases b<;>decide+kernel
end aaa.aeP
end
end
section
/- AsterMandatory71 -/
section
/-! Excess incidence on a selected factor forces a prescribed
power in every layer. This step only uses the ordinary surface bound. -/
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
/-- Use all first-order points, including the points where the chosen
coordinate derivative vanishes but some other derivative does not. -/
def dWk(H:MvPolynomial Coord E)(T:Finset J)(y:J→ Coord→E):=
 T.filter fun x=>H∉afE (y x) 2
theorem dWm(hm:Model B H b u)(hh:B.aeS H T y (fun _=>1) A C)
  (hd:pderiv 3 H≠0):
  (T.card:ℚ)-A*mixed B.a B.b b u b u/2≤(dWk H T y).card:=by
 let v:J→ℕ:=fun x=>if H∈afE (y x) 2 then 1 else 0
 have ho (x) (hx:x∈T):H∈afE (y x) (v x+1):=by
  unfold v
  split
  · assumption
  exact hh.orders x hx
 have hw:0 < ∑x∈T,(v x+1):=hh.weight.trans_le
  (sum_le_sum fun x _=>Nat.le_add_left 1 (v x))
 have sc:B.aeS H T y (fun x=>v x+1) A C:=
  ⟨hh.prime,hh.standard,ho,hw,hh.fixed,hh.mobile,hh.aBq,hh.aBz⟩
 have hf:=B.azZ.mp hm.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.azZ.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have h₀:=sc.proper (v:=v) (afh hd) hf' (hm.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.aBk 3 (ho x hx)))
 have he:(∑x∈T,v x*(v x+1))=(T.filter fun x=>H∈afE (y x) 2).card*2:=by
  calc
   _= ∑x∈T,if H∈afE (y x) 2 then 2 else 0:=by
    refine sum_congr rfl (fun x _=> ?_)
    unfold v
    split<;>decide
   _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
 rw[he,Nat.cast_mul,Nat.cast_ofNat] at h₀
 have hx:=card_filter_add_card_filter_not (s:=T) (fun x=>H∈afE (y x) 2)
 change _+(dWk H T y).card=_ at hx
 rw[←hx,Nat.cast_add]
 linarith only[h₀]
theorem dWl(hm:Model B H b u)(hh:B.aeS H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(dWk H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈dWk H T y,F∈afE (y x) j)(hz:z<j):
  H∣F:=by
 by_contra hn
 let v:=fun x=>if H∉afE (y x) 2 then j else 0
 have hc (x) (hx:x∈T):F∈Ideal.span {H}⊔afE (y x) (v x):=by
  apply Ideal.mem_sup_right
  unfold v
  split
  · rename_i he
    exact ho _ (mem_filter.mpr ⟨hx,he⟩)
  exact aku.mpr (fun _ h=>by omega)
 have h₀:=hh.proper (fun h=>hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
 have he:(∑x∈T,v x*1:ℕ)=j*(dWk H T y).card:=by
  simp only[v,mul_one,←sum_filter,sum_const,smul_eq_mul]
  exact mul_comm _ _
 rw[he,Nat.cast_mul] at h₀
 have hi:((z:ℚ)+1)*(dWk H T y).card≤j*(dWk H T y).card:=by
  exact_mod_cast Nat.mul_le_mul_right _ hz
 linarith only[hl,h₀,hi]
theorem dWn(hm:Model B H b u)(hh:B.aeS H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(dWk H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈dWk H T y,F∈afE (y x) j):
  H^(j-z)∣F:=by
 induction j generalizing F with
 | zero=>simp
 | succ j ih=>
  by_cases hz:z<j+1
  · obtain⟨G,rfl⟩:=dWl hm hh hl hf ho hz
    rw[show j+1-z=j-z+1 by omega,pow_succ']
    apply mul_dvd_mul_left
    apply ih (aCg hf hm.prime.ne_zero)
    intro x hx
    obtain⟨hx₀,hx₁⟩:=mem_filter.mp hx
    have he:=hh.orders x hx₀
    obtain⟨n,hen⟩:=Exact.aAQ (y x) hm.prime.ne_zero
    have hlo:1≤n:=hen.order.mp he
    have hhi:¬2≤n:=fun h=>hx₁ (hen.order.mpr h)
    have eqn:n=1:=by omega
    subst n
    exact hen.divide (ho x hx)
  rw[Nat.sub_eq_zero_of_le (by omega:j+1≤z),pow_zero]
  exact one_dvd _
theorem aB4.dWg(hm:Model B H b u)(hh:B.aeS H S y (fun _=>1) A C)
  (hd:pderiv 3 H≠0)(hs:S⊆T)
  (hl:A*mixed B.a B.b b u a w <
   ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u/2)):
  aB4 H T y a w b u z:=by
 have hb:=hm.degree
 have hu:=hm.index
 rw[hm.agE.first,aCu] at hb
 rw[hm.agE.second] at hu
 refine⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho=> ?_⟩
 rw[←aCa hm.agE.toStandard] at hF
 exact dWn hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
  (dWm hm hh hd) (by positivity))) hF (fun x hx=>ho x (hs (mem_filter.mp hx).1))
end aaa.aeP
end
end
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
theorem dWo(g:MidSetup f y)
  (hh:ajI b u a w<((z:ℚ)+1)*((T.card:ℚ)-ajF b u/2)):
  aB4 H f.aaR y a w b u z:=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 apply aB4.dWg (h.model hg.toRoom) (h.dWf g hg) h.derivative h.inside
 rw[hg.dWd,hg.dWd]
 exact hh
end Full
/-- Store the chosen scale and both rate bounds at all hits of a factor. -/
structure dWa(H:MvPolynomial Coord E) (T:Finset K) (y:K→ Coord→E)
  (b u:ℕ)(s A:ℚ) where
 box:Box Coord
 scale:ℕ
 gauge:Gauge box b u scale s
 aCF:box.aeS H T y (fun _=>1) (A/(scale:ℚ)^2) (118040/(scale:ℚ))
def dWb(b u:ℕ)(s A:ℚ)(a w:ℕ):=(A/720)*aC6 b u s a w
theorem Gauge.dWi(h:Gauge B b u l s)(A:ℚ)(a w:ℕ):
  (A/(l:ℚ)^2)*mixed B.a B.b b u a w=dWb b u s A a w:=by
 rw[dWb,←h.aDD,←aDN h.speed.pos]
 ring
namespace Full
variable(h:Full f y H b u T)
include h
theorem dWj(c:dWa H T y b u s A)
  (hh:dWb b u s A a w<((z:ℚ)+1)*((T.card:ℚ)-dWb b u s A b u/2)):
  aB4 H f.aaR y a w b u z:=by
 apply aB4.dWg (h.model c.gauge.toRoom) c.aCF h.derivative h.inside
 rw[c.gauge.dWi,c.gauge.dWi]
 exact hh
theorem dWc(c:dWa H T y b u s A)
  (hG:G∈flat.frame E a w)(hn:¬H∣G)(hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤dWb b u s A a w:=by
 rw[←aCa c.gauge.toStandard] at hG
 have he:=(h.model c.gauge.toRoom).aCA c.aCF
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,c.gauge.dWi] at he
 exact he
theorem dWh(g:MidSetup f y):
  Nonempty (dWa H T y b u (ajL b u) (118040^2)):=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 exact⟨⟨B,l,hg,h.dWf g hg⟩⟩
theorem dWp(g:bGa k f y)
  (hR:ayJ k m H)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {H}∧F.totalDegree≤7652∧aeU k F ∧
   ∀z∈T,eval (y z) F=0):
  Nonempty (dWa H T y b u (ajL b u) 7770000000):=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 have hb:=hg.band h.toTypeCap h.active
 have hj:=g.afc h.inside
 have ha:=hb.dPS g.afn g.properties hj hR hm haux
 refine⟨⟨B,l,hg,hb.dWe g.afn (by decide) hj ?_ ?_ (by norm_num) ha⟩⟩
 · intro z hz
   rw[afF,aeval_eq_eval]
   exact h.afN z hz
 simpa using card_pos.mpr h.nonempty
end Full
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field E][Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
 {H D:MvPolynomial Coord E}{B:Box Coord}
 {a w b u n s r t z l m:ℕ}
 {fam:Family}{T S:Finset K}{y:K→ Coord→E}
/-- Short auxiliary, with no prior divisor required. -/
def gwZ(b u:ℕ):Bool:=
 decide (dLX 7619 3284 b u 0 0 0≤243501402260326)
def dGz(b u:ℕ):ℕ:=
 if gwZ b u then 7766500000 else 118023^2
def ndF(b u:ℕ):ℕ:=
 if gwZ b u then 7770000000 else 118040^2
theorem gwZ.sound(hb:0<b)(hu:0<u)(he:gwZ b u):
  (aDE 7619 3284 b u 0 0 0 7619:ℚ)<f2I:=by
 unfold gwZ at he
 rw[decide_eq_true_eq,gj4 hb hu] at he
 refine lt_of_le_of_lt (Nat.cast_le.mpr he) ?_
 norm_num[f2I,adI.Entry.aFf]
/-- Separate rounding keeps both terms available for intersection estimates. -/
def ndB(b u a w d:ℕ):=
 nco (ndF b u*gjO (ajQ u) b u (ajL b u) a w) (720*dNi*d)
def ndE(b u z:ℕ):=
 ndB b u b u 2+ndB b u 144500 63000 (z+1)
theorem ndB.bound(b u a w d:ℕ)(hd:0<d):
  dWb b u (ajL b u) (ndF b u) a w ≤
   (d:ℚ)*((dNi:ℚ)*ndB b u a w d):=by
 have hh:ndF b u*gjO (ajQ u) b u (ajL b u) a w ≤
   720*dNi*d*ndB b u a w d:=nco.mul _ _ (by unfold dNi;positivity)
 have he:=(Nat.cast_le (α:=ℚ)).mpr hh
 push_cast at he
 have hs:33*ajQ u≤ajL b u:=le_max_left _ _
 rw[gjS (u:=u) hs] at he
 unfold dWb aC6
 unfold gjT at he
 linarith only[he]
namespace Full
variable(h:Full fam y H b u T)
include h
theorem ndA(g:bGa k fam y)
  (hR:ayJ k m H)(hm:m≤1100000000):
  Nonempty (dWa H T y b u (ajL b u) (ndF b u)):=by
 obtain⟨B,l,hg⟩:=aE2 h.low h.small
 have hb:=hg.band h.toTypeCap h.active
 have hj:=g.afc h.inside
 have ha:aeR (B.aeX E) (Ideal.span {H}) T y (fun _=>1) 2
   ((ndF b u:ℚ)/(l:ℚ)^2):=by
  unfold ndF
  split
  · rename_i hh
    have h₀:=gwZ.sound h.degree_pos (lt_of_lt_of_le Dp h.low) hh
    have hx:=g.supply'.aEn (aB4.none _ _ _ _ 0)
     h.toTypeCap h.derivative (h.coprime (D:=1) (by simp)) Dp h₀
    obtain⟨F,hF,hf,_,hs,hv⟩:=hx.subset h.inside
    have hcut:=hb.dPS g.afn g.properties hj hR hm ⟨F,hF,hf.trans Dp,hs,hv⟩
    exact hcut.mono (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact(hb.f3I g.afn Dp hj).mono
   (div_le_div_of_nonneg_right (by norm_num) (by positivity))
 refine⟨⟨B,l,hg,hb.dWe g.afn Dp hj ?_ ?_ (by positivity) ha⟩⟩
 · intro z hz
   rw[afF,aeval_eq_eval]
   exact h.afN z hz
 simpa using card_pos.mpr h.nonempty
theorem ndD(g:bGa k fam y)(hR:ayJ k m H)(hm:m≤1100000000)
  (hh:dNi*ndE b u z<T.card):
  aB4 H fam.aaR y 144500 63000 b u z:=by
 obtain⟨c⟩:=h.ndA g hR hm
 apply h.dWj c
 have he:=(Nat.cast_lt (α:=ℚ)).mpr hh
 unfold ndE at he
 push_cast at he
 have hx:=ndB.bound b u b u 2 Dp
 have hz:=ndB.bound b u 144500 63000 (z+1) (by omega)
 rw[Nat.cast_add,Nat.cast_one] at hz
 rw[Nat.cast_ofNat] at hx
 refine lt_of_le_of_lt hz (mul_lt_mul_of_pos_left ?_ (by positivity))
 linarith only[he,hx]
theorem ndC(g:bGa k fam y)(hR:ayJ k m H)(hm:m≤1100000000)
  (hD:D∈flat.frame E a w)(hn:¬H∣D)(hh:∀x∈T,eval (y x) D=0):
  T.card≤dNi*ndB b u a w 1:=by
 obtain⟨c⟩:=h.ndA g hR hm
 have hx:=(h.dWc c hD hn hh).trans (ndB.bound b u a w 1 Dp)
 apply(Nat.cast_le (α:=ℚ)).mp
 simpa using hx
end Full
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol aaq
open scoped Classical Pointwise
variable{a w b u c d r t z n:ℕ}
theorem ndz(a w:ℕ)(hb:b≤c)(hu:u≤d):
  aDc a w c d≤aDc a w b u:=by
 unfold aDc
 split
 · rename_i h
   rw[if_pos (And.intro (hb.trans h.1) (hu.trans h.2))]
   rw[←flat.azT ℚ,←flat.azT ℚ]
   exact Submodule.finrank_mono
    (flat.azR (Nat.sub_le_sub_left hb _) (Nat.sub_le_sub_left hu _))
 exact Nat.zero_le _
theorem gw3(a w r t z n:ℕ)(hb:b≤c)(hu:u≤d):
  aDE a w c d r t z n≤aDE a w b u r t z n:=
 sum_le_sum fun j _=>ndz a w
  (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) hb) _)
  (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) hu) _)
def dLY(b u:ℕ):=(aDE 540 235 b u 0 0 0 540:ℚ)<8644116242878/46108
theorem dLY.mono(h:dLY b u)(hb:b≤c)(hu:u≤d):dLY c d:=
 lt_of_le_of_lt (Nat.cast_le.mpr (gw3 _ _ _ _ _ _ hb hu)) h
theorem dLY.checked(hb:0<b)(hu:0<u)
  (h:dLX 540 235 b u 0 0 0≤187475410):dLY b u:=by
 rw[gj4 hb hu] at h
 exact lt_of_le_of_lt (Nat.cast_le.mpr h) (by norm_num)
theorem dLY.failed(hb:0<b)(hu:0<u)
  (h:187475410<dLX 540 235 b u 0 0 0):¬ dLY b u:=by
 rw[gj4 hb hu] at h
 have hh:187475411≤aDE 540 235 b u 0 0 0 540:=h
 exact not_lt.mpr (le_trans (by norm_num) (Nat.cast_le.mpr hh))
/-- Inclusive ranges for the exceptional active factors. -/
theorem dLY.small(h:¬ dLY b u)(hu:3≤u)(hw:u≤3*b):
  b≤130∧u≤37:=by
 constructor
 · by_contra! hb
   exact h ((checked (b:=131) (u:=3) Dp Dp Kq).mono hb hu)
 · by_contra! hx
   exact h ((checked (b:=13) (u:=38) Dp Dp Kq).mono (by omega) hx)
/-- The least ordinary degree of an active factor that can be paid by the pocket. -/
theorem dLY.aaS(h:dLY b u)(hw:u≤3*b):13≤b:=by
 by_contra! hb
 exact failed (b:=12) (u:=36) Dp Dp Kq (h.mono (by omega) (by omega))
theorem dLY.out(h:dLY b u)(hc:0<c)(hd:0<d)
  (hv:187475410<dLX 540 235 c d 0 0 0):c<b∨d<u:=by
 by_contra! ha
 exact failed hc hd hv (h.mono ha.1 ha.2)
/-- The lower affine envelope of the active auxiliary region. -/
theorem dLY.line(h:dLY b u)(hu:3≤u)(hw:u≤3*b):
  4939≤35*b+118*u:=by
 have hb:=h.aaS hw
 have h3:=h.out (c:=130) (d:=3) Dp Dp Kq
 have h5:=h.out (c:=127) (d:=5) Dp Dp Kq
 have h9:=h.out (c:=120) (d:=9) Dp Dp Kq
 have h16:=h.out (c:=107) (d:=16) Dp Dp Kq
 have h25:=h.out (c:=83) (d:=25) Dp Dp Kq
 have h32:=h.out (c:=53) (d:=32) Dp Dp Kq
 have h35:=h.out (c:=29) (d:=35) Dp Dp Kq
 have h36:=h.out (c:=19) (d:=36) Dp Dp Kq
 have h37:=h.out (c:=16) (d:=37) Dp Dp Kq
 omega
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J ι:Type} [Field E]
 {H D:MvPolynomial Coord E}{V:Submodule E (MvPolynomial Coord E)}
 {a w z r t j n:ℕ}{T:Finset J}{y:J→ Coord→E}
theorem aCN.ndo(h:aCN T y a w j V)
  (hp:aB4 D T y a w r t z):
  finrank E V≤aDc a w ((j-z)*r) ((j-z)*t):=by
 have hn:=pow_ne_zero (j-z) hp.ne
 have he:∀p∈V,D^(j-z)∣p:=
  fun p hh=>hp.divides (h.cap hh) (h.adO p hh)
 rw[←aDh hn he]
 refine Envelope.rank (Envelope.aDF h.cap hn ?_ ?_)
 · rw[aDH hp.ne]
   exact Nat.mul_le_mul_left _ hp.degree
 rw[aDv hp.ne]
 exact Nat.mul_le_mul_left _ hp.index
theorem aCO.ndo{P:ℕ→MvPolynomial Coord E→ Prop}{σ:ℚ}
  (s:aCO T y a w n P σ)(hp:aB4 D T y a w r t z):
  σ≤((z*aDc a w 0 0+aDE a w r t 0 0 0 n:ℕ):ℚ):=by
 let f:=fun i:ℕ=>aDc a w ((i+1-z)*r) ((i+1-z)*t)
 refine s.lower.trans (Nat.cast_le.mpr (le_trans
  (show(∑i∈range n,finrank E (s.aDZ i))≤ ∑i∈range n,f i from
   sum_le_sum fun i hi=>(s.proper i (mem_range.mp hi)).ndo hp) ?_))
 refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show n≤z+n by omega))
  (f:=f) (fun i _ _=>Nat.zero_le _)) ?_
 rw[sum_range_add]
 apply add_le_add
 · have eq: ∑i∈range z,f i= ∑_i∈range z,aDc a w 0 0:=by
    apply sum_congr rfl
    intro i hi
    have:=mem_range.mp hi
    simp only[f,show i+1-z=0 by omega,zero_mul]
   rw[eq,sum_const,card_range,smul_eq_mul]
 unfold aDE
 apply sum_le_sum
 intro i _
 simp only[f,aDR,show z+i+1-z=i+1 by omega,mul_zero,zero_add,le_refl]
theorem aB4.ndp{s:Finset ι}{F:ι→MvPolynomial Coord E}{b u:ι→ℕ}
  (hp:∀i∈s,aB4 (F i) T y a w (b i) (u i) z)
  (hc:∀i∈s, ∀j∈s,i≠j→IsRelPrime (F i) (F j)):
  aB4 (∏i∈s,F i) T y a w (∑i∈s,b i) (∑i∈s,u i) z:=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  rw[prod_empty,sum_empty,sum_empty]
  exact none ..
 | @insert i s hi ih=>
  rw[prod_insert hi,sum_insert hi,sum_insert hi]
  have hs:s⊆insert i s:=subset_insert _ _
  apply(hp i (mem_insert_self ..)).two
   (ih (fun j hj=>hp j (hs hj)) (fun j hj k hk=>hc j (hs hj) k (hs hk)))
  exact IsRelPrime.prod_right fun j hj=>
   hc i (mem_insert_self ..) j (hs hj) (fun h=>hi (h.symm ▸ hj))
theorem ndn:aDc 144500 63000 0 0=803242424113670751:=by
 have hh:=aQ2 144500 63000 0 0
 have hh':amt (aQ1 144500 63000 0 0)=864*803242424113670751:=by decide+kernel
 omega
def ndh(r t z:ℕ):Prop:=
 gjs<z*803242424113670751+dLX 144500 63000 r t 0 0 0
instance:Decidable (ndh r t z):=by unfold ndh;infer_instance
theorem MidSetup.ndm{fam:Family}{y₀:K→ Coord→E} [Infinite E]
  (g:MidSetup fam y₀)(hp:aB4 D fam.aaR y₀ 144500 63000 r t z)
  (hr:0<r)(ht:0<t):ndh r t z:=by
 have hs:=g.abd.ndo hp
 rw[ndn] at hs
 rw[ndh,gj4 hr ht]
 exact Nat.cast_lt.mp (gWD.trans_le hs)
/-- An inadmissible corner excludes all larger products. -/
theorem MidSetup.gUI{fam:Family}{y₀:K→ Coord→E} [Infinite E]
  (g:MidSetup fam y₀)(hp:aB4 D fam.aaR y₀ 144500 63000 r t z)
  {a w:ℕ}(ha:0<a)(hw:0<w)(he:¬ ndh a w z):
  r<a∨t<w:=by
 by_contra! h
 exact he (g.ndm (hp.narrow le_rfl le_rfl h.1 h.2 le_rfl) ha hw)
theorem MidSetup.lHc{fam:Family}{y₀:K→ Coord→E} [Infinite E]
  (g:MidSetup fam y₀)(hp:aB4 D fam.aaR y₀ 144500 63000 r t z)
  (hr:t≤3*r)(ht:3≤t){a w:ℕ}(ha:0<a)(hw:0<w)
  (he:¬ ndh a 3 z)(hf:¬ ndh ((w+2)/3) w z):
  r<a∧t<w:=by
 have h₁:=g.gUI hp ha Dp he
 have h₂:=g.gUI hp (by omega) hw hf
 omega
theorem MidSetup.ndj {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : aB4 D fam.aaR y₀ 144500 63000 r t 297)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 108 ∧ t ≤ 30 :=
  by have hh := g.lHc hp hr ht (a:=109) (w:=31) Dp Dp
       Kq Kq
     omega
theorem MidSetup.ndk {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : aB4 D fam.aaR y₀ 144500 63000 r t 300)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 109 ∧ t ≤ 31 :=
  by have hh := g.lHc hp hr ht (a:=110) (w:=32) Dp Dp
       Kq Kq
     omega
theorem MidSetup.ndi {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : aB4 D fam.aaR y₀ 144500 63000 r t 250)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 99 ∧ t ≤ 28 :=
  by have hh := g.lHc hp hr ht (a:=100) (w:=29) Dp Dp
       Kq Kq
     omega
theorem MidSetup.ndl {fam : Family} {y₀ : K → Coord → E} [Infinite E]
    (g : MidSetup fam y₀) (hp : aB4 D fam.aaR y₀ 144500 63000 r t 400)
    (hr : t ≤ 3*r) (ht : 3 ≤ t) : r ≤ 136 ∧ t ≤ 38 :=
  by have hh := g.lHc hp hr ht (a:=137) (w:=39) Dp Dp
       Kq Kq
     omega
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol Raw aeP aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field E][Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP E 2130706433]
 {F G H:ahI k}{b u z m:ℕ}
 {fam:Family}{y:K→ Coord→E}{S:Finset (ahI k)}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
/-- Paying more than the threshold forces this component in interpolation rows. -/
def ndG(fam:Family)(y:K→ Coord→E)(z:ℕ)(H:ahI k):Prop:=
 3∈(toE H).vars∧H.totalDegree≤251 ∧
  dNi*ndE H.totalDegree (Raw.index H) z<(akt fam y H).card
theorem ndG.full(h:ndG fam y z H)(a:Atom F H):
  Full fam y (toE H) H.totalDegree (Raw.index H) (akt fam y H):=
 ⟨⟨a.aHq,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt h.2.2),
  fun _ hx=>(mem_filter.mp hx).2⟩,h.1,h.2.1⟩
theorem ndG.aE7(h:ndG fam y z H)(g:bGa k fam y)(a:Atom F H)
  (hp:ayJ k m (toE H))(hm:m≤1100000000):
  aB4 (toE H) fam.aaR y 144500 63000 H.totalDegree (Raw.index H) z:=
 (h.full a).ndD g hp hm h.2.2
theorem ndG.group(g:bGa k fam y)
  (hr:∀H∈S,ndG fam y z H)(ha:∀H∈S,Atom F H)
  (hp:∀H∈S,ayJ k m (toE H))(hm:m≤1100000000)
  (hd:∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)):
  aB4 (toE (∏H∈S,H)) fam.aaR y 144500 63000
   (∑H∈S,H.totalDegree) (∑H∈S,Raw.index H) z:=by
 rw[map_prod]
 exact aB4.ndp (fun H hH=>(hr H hH).aE7 g (ha H hH) (hp H hH) hm) hd
theorem ndG.limit(g:bGa k fam y)
  (hr:∀H∈S,ndG fam y 297 H)(ha:∀H∈S,Atom F H)
  (hp:∀H∈S,ayJ k m (toE H))(hm:m≤1100000000)
  (hd:∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)):
  (∑H∈S,H.totalDegree)≤108∧(∑H∈S,Raw.index H)≤30:=by
 rcases S.eq_empty_or_nonempty with h|⟨H,hH⟩
 · simp[h]
 apply g.toMidSetup.ndj (ndG.group g hr ha hp hm hd)
 · rw[mul_sum]
   exact sum_le_sum fun G _=>aGb G
 exact((hr H hH).full (ha H hH)).low.trans (single_le_sum (f:=Raw.index) (fun _ _=>Nat.zero_le _) hH)
end aaa.adI
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E][Infinite E]
 {H:Poly E}{b u n s v f R ε:ℕ}
 {T T₀:Finset J}{y:J→ Coord→E}{P:ℕ→ Poly E→ Prop}
/-- Exact one-prime arithmetic. Here n is the actual label count. -/
def dNh(b u n s v f R ε:ℕ):Prop:=
 let A:=dLX 144500 63000 b u 0 0 0
 A≤gjs∧gxa b u b u n s v f R (gjs-A) ε
instance:Decidable (dNh b u n s v f R ε):=by
 unfold dNh;dsimp only;infer_instance
theorem dNh.count(hc:dNh b u n s v f R ε)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hH:TypeCap H b u)(hd:pderiv 3 H≠0)(ha:Accessible (Ideal.span {H}))
  (hT:T⊆T₀)(hv:∀x∈T,eval (y x) H=0)
  (hchart:gWp H T y s v f R):T.card<n:=by
 by_contra! hn
 have hb:0<H.totalDegree:=hH.degree.symm ▸ hH.degree_pos
 have hu:0< idx H:=by
  have hw:=hc.2.2.2.2.2.2.2.2.1
  by_contra! hz
  have hzero:u=0:=by have:=hH.index;omega
  rw[hzero] at hw
  simp[gjO] at hw
 apply hs.hC5 (I:={H}) hT
 · simpa using hH.prime
 · simp
 · simpa using hd
 · simpa using ha
 · simpa using hb
 · simpa using hu
 · simpa using hv
 intro m _ he
 have hm:(n:ℚ)≤ m H:=
  (Nat.cast_le.mpr hn).trans_eq (by simpa using he.symm)
 unfold hC6
 simp only[prod_singleton,hH.degree,hH.index]
 let A:=dLX 144500 63000 b u 0 0 0
 refine⟨fun _=>gjs-A,?_,?_⟩
 · rw[sum_singleton]
   exact le_of_eq (Nat.add_sub_of_le hc.1)
 intro G hG
 obtain rfl:=mem_singleton.mp hG
 exact⟨n,s,v,f,R,ε,hm,by rw[hH.degree,hH.index];exact hc.2,hchart⟩
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {H:MvPolynomial Coord E}{b u n s ε:ℕ}
 {fam:Family}{T:Finset K}{y:K→ Coord→E}
/-- Natural vertical speed. The horizontal speed is recorded in twentieths
    and n counts blocks of one trillion labels. -/
def dLV(b u n s ε:ℕ):Prop:=
 33*ajQ u≤ s∧40*(b-1)≤ s ∧
  dNh b u (dNi*n) s (ajQ u) (dGz b u) 118023 ε
instance:Decidable (dLV b u n s ε):=by unfold dLV;infer_instance
theorem dLV.count(hc:dLV b u n s ε)
  (g:MidSetup fam y)(h:Full fam y H b u T)(ha:Accessible (Ideal.span {H}))
  (hchart:gWp H T y s (ajQ u) (dGz b u) 118023):
  T.card<dNi*n:=
 hc.2.2.count g.abd h.toTypeCap h.derivative ha h.inside h.afN hchart
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq adI.Mix.Profile
variable{b u s v f R:ℕ}{wide:Bool}
def topδ19(f:ℕ):=min 330
 ((250000*f-250000*21000000-75521*76061*64013)/(75521*76061*380))
def gw1(s v f R:ℕ)(wide:Bool):=
 R=354069 ∧
  ((wide=true∧s=5440∧v=117∧f=5821000000) ∨
   (wide=false∧s=7320∧v=185∧f=2370000000))
def gw0(b u s v f R:ℕ):=
 R=118023∧b≤316∧s=20*(s/20)∧40*(b-1)≤ s∧2*u≤v+5 ∧
  (dPm (s/20) v f 1 (topδ19 f) ∨
   dPm (s/20) v f 2 (topδ19 f) ∨
   dPm (s/20) v f 3 (topδ19 f))
def nLn(b u s v f R:ℕ):=
 R=118023∧40*(b-1)≤ s∧33*v≤ s∧2*u≤v+5 ∧
  (f=118023^2 ∨
   (b≤251∧f=7766500000∧(gwZ b u=true∨dLX 540 235 b u 0 0 0≤187475410)))
def dNg(b u s v f R:ℕ)(wide:Bool):=
 nLn b u s v f R ∨
  (dLX 540 235 b u 0 0 0≤187475410 ∧
   (gw1 s v f R wide∨gw0 b u s v f R))
instance:Decidable (gw1 s v f R wide):=by unfold gw1;infer_instance
instance:Decidable (gw0 b u s v f R):=by unfold gw0;infer_instance
instance:Decidable (nLn b u s v f R):=by unfold nLn;infer_instance
instance:Decidable (dNg b u s v f R wide):=by unfold dNg;infer_instance
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open Raw aeP aaq ProximityPrize.Benchmark abk.asb
open scoped Classical Pointwise
def ceZ(b u q:ℕ):Prop:=
 ∀{k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  {ρ:K →+* k}{fam:Family}{F H:ahI k}{T:Finset K},
  Atom F H →
  Full fam (ajD E ρ fam) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
   H.totalDegree (Raw.index H) T →
  bGa k fam (ajD E ρ fam) →
  ayJ k 1100000000 (MvPolynomial.map (algebraMap (Polynomial k) E) H) →
  ajh fam 132167→H.totalDegree=b→Raw.index H=u→T.card≤1000000000000*q
variable{b u q j:ℕ}
theorem ceZ.mono(hb:ceZ b u q)(h:q≤j):ceZ b u j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf g hp fit he hu
 exact(hb ha hf g hp fit he hu).trans (Nat.mul_le_mul_left _ h)
end aaa.adI
namespace aaa.aeP
def dNf(b u n:ℕ)(wide:Bool):Prop:=
 ∃s v f R ε,dNg b u s v f R wide∧dNh b u (dNi*n) s v f R ε
end aaa.aeP
namespace aaa.bo9
open aeP adI aaq
variable{a u n s:ℕ}
def dLR(a u n:ℕ):=
 dL1 a u n∨ceZ a u n∨(∀wide,dNf a u n wide)
theorem dLW{ε:ℕ}(hh:dLV a u n s ε)
  (ha:a≤251)(hu:3≤u):dLR a u n:=by
 refine Or.inr (Or.inr ?_)
 intro wide
 refine⟨s,ajQ u,dGz a u,118023,ε,.inl ⟨rfl,hh.2.1,hh.1,?_,?_⟩,hh.2.2⟩
 · unfold ajQ
   omega
 unfold dGz
 split
 · exact Or.inr ⟨ha,rfl,Or.inl (by assumption)⟩
 exact Or.inl rfl
theorem dLZ{a u:ℕ}(hb:0<a)(hu:0<u):
  dLY a u↔dLX 540 235 a u 0 0 0≤187475410:=
 ⟨fun h=>le_of_not_gt (fun he=>dLY.failed hb hu he h),dLY.checked hb hu⟩
end aaa.bo9
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
open ce2.ce0 bF1.c5K
def c7h(n:ℕ):=if n≤3 then 2 else 3
theorem j72[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+c7h n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:j71 5 l p r=true) (hp:p≤n) (hr:r≤5)
   (hx:z≤l∨5≤l):m+r≤ν.degree+z+j:=
  j8b rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+c7h n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z
 have hb:=liftRow j8a hn Dp (by omega)
 have hd:c7h n=2∨(c7h n=3∧n=4):=by unfold c7h;split<;>omega
 by_cases hz:z=0
 · by_cases h4:n=4
   · have h:=liftRow j75 (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow j74 (by omega) Dp (by omega)
     omega
   have h:=liftRow j73 hn Dp (by omega)
   omega
 by_cases h4:n=4
 · by_cases h1:z=1
   · have h:=liftRow j77 (by omega) Dp (by omega)
     omega
   by_cases hz:z≤3
   · have h:=liftRow j79 (by omega) Dp (by omega)
     omega
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow j78 (by omega) Dp (by omega)
   omega
 by_cases h1:z=1
 · have h:=liftRow j76 hn Dp (by omega)
   omega
 omega
theorem deu[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+c7h n≤ν.degree+level α β 2 h ∧
  2*m+n≤2*ν.degree+mid α β h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,h⟩:=c5L hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(j72 hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,h⟩:=c5L hne α β 2
   rw[h,←add_assoc ν.degree]
   exact(j72 hν hw hH he hm hj hn hn' hmin).2.1
 obtain⟨j,hj,hh⟩:=c5O hne α β
 rw[hh]
 have hz:=(j72 hν hw hH he hm hj hn hn' hmin).2.2
 omega
end aaa.adI.c2Q
end
end
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.adI.bFY
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F H:ahI k}{b j q:ℕ}
theorem des(ρ:K →+* k)(h:ajh fam 132178):
  dej (aSW ρ) (word ρ fam) 132178 178276:=by
 have occ (z:K) (hz:z∈fam.aaR):
   178276≤(∑i,if ((fam.g z).map ρ).eval (aSW ρ i)=word ρ fam i then 1 else 0:ℕ):=by
  obtain⟨s,hs,hh⟩:=aTj ρ fam hz
  rw[←hs]
  calc
   _= ∑i∈s,(1:ℕ):=by simp
   _≤ ∑i∈s,if ((fam.g z).map ρ).eval (aSW ρ i)=word ρ fam i then 1 else 0:=by
    exact sum_le_sum fun i hi=>by rw[if_pos (hh i hi)]
   _≤_:=sum_le_sum_of_subset (subset_univ _)
 obtain⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp fam.many
 exact dej.dex (fun he=>hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective he)))
  ((Polynomial.natDegree_map_le ..).trans (h x hx)) ((Polynomial.natDegree_map_le ..).trans (h y hy))
  (occ x hx) (occ y hy)
theorem ce4(ρ:K →+* k)(h:ajh fam 132167):
  dej (aSW ρ) (word ρ fam) 132178 178276:=
 des ρ (fun z hz=>(h z hz).trans (by decide:132167≤132178))
theorem dez:Profile 132178 6 16 14 44 6481380:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨44,92,3,by decide+kernel⟩
 · exact⟨16,174,3,by decide+kernel⟩
 · exact⟨44,420,7,by decide+kernel⟩
 · exact⟨44,634,9,by decide+kernel⟩
 · exact⟨44,924,11,by decide+kernel⟩
def ce9(b:ℕ):cfI:=
 ⟨30,14*2*262144+44*(132178*b),44,30*2*262144+6481380*(b-2)⟩
open abk.asb
variable{ν:Shape}{μ:I→ℕ}
include E in
theorem deA{u:ℕ}(hdata:dej (aSW ρ) (word ρ fam) 132178 178276)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤8)
  (hp:ν.degree=2∧u=6∨3≤ν.degree∧ν.degree≤4∧u=7)
  (hv:c2R (aSW ρ) (word ρ fam) μ H ν u):
  (ce9 H.totalDegree).cfM (altitude 132178 H) (∑i,μ i):=by
 have h₁:=deD E (aTl ρ) IRSProfile.card_index dez hf (by omega)
  (hdata.ce5 (aTl ρ) IRSProfile.card_index (by decide) (by decide) _) (by decide) hv
 change (16+14)*(∑i,μ i)+14*((u+2)/3)*262144+44*(132178*H.totalDegree)
  ≤ 44*altitude 132178 H+(16+14)*ν.degree*262144+6481380*(H.totalDegree-ν.degree) at h₁
 have h₂:=dem hf
 simp only[ce9,cfI.cfM]
 omega
theorem deB{L t S:ℕ}(hd:b≤8)(ht:t≤b)(hl:L≤(b+6)*178276+11*b)
  (hs:2*S+262144*5+3*132178*t≤3*L+2*262144*t):
  (ce9 b).cfM L S:=by
 simp only[ce9,cfI.cfM]
 omega
def dek(ρ:K →+* k)(fam:Family)(μ:I→ℕ)(H:ahI k):=
 (∃ν:Shape,fiber H ν≠0∧3≤ν.degree∧ν.degree≤4 ∧
  c2R (aSW ρ) (word ρ fam) μ H ν 7) ∨
 (∃t:ℕ,t≤H.totalDegree ∧
  2*(∑i,μ i)+262144*5+3*132178*t≤3*altitude 132178 H+2*262144*t)
def dei:Prop:=
 ∀{k:Type} [Field k] [CharP k 2130706433] {ρ:K →+* k} {fam:Family}
  {μ:I→ℕ}{H:ahI k},H≠0→Raw.index H=6 →
  (∀x∈H.support,ord x=6→3≤c2Q.size (c2Q.pos x)) →
  (∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)) →
  dek ρ fam μ H
include E in
theorem cfa(ha:dei)(hdata:dej (aSW ρ) (word ρ fam) 132178 178276)
  (hH:H≠0)(hu:Raw.index H=6)(hd:H.totalDegree≤8)
  (hl:altitude 132178 H≤(H.totalDegree+6)*178276+11*H.totalDegree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  (ce9 H.totalDegree).cfM (altitude 132178 H) (∑i,μ i):=by
 by_cases hmin:∀x∈H.support,ord x=6→3≤c2Q.size (c2Q.pos x)
 · rcases ha hH hu hmin hm with ⟨ν,hf,h₁,h₂,hv⟩ | ⟨t,ht,hs⟩
   · exact deA (E:=E) hdata hf hd (Or.inr ⟨h₁,h₂,rfl⟩) hv
   · exact deB hd ht hl hs
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ad8] at hw
 simp only[c2Q.size,c2Q.pos] at hz
 have hν:ν.degree=2:=by simp[ν,adW];omega
 have hw':ord ν=6:=by simpa[ν,ad8] using hw
 exact deA (E:=E) hdata hf hd (Or.inl ⟨hν,rfl⟩)
  (db4 (Or.inl rfl) (Finsupp.erase_same ..) hw' hu hf hm)
open c2Q
theorem ce8:dei:=by
 intro k _ _ ρ fam μ H hH hu hmin hm
 have hu':6=6∨6=7:=Or.inl rfl
 by_cases hh:∀x∈H.support,ord x=6→5≤size (pos x)
 · obtain⟨t,_,ht,_,_,h₅⟩:=dew hu' hu hH (aTl ρ)
    IRSProfile.card_index hm 132178 hh
   exact Or.inr ⟨t,ht,h₅⟩
 push Not at hh
 obtain⟨x,hx,hw,hz⟩:=hh
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 have hν:ν.degree=size (pos x):=by simp[ν,c2Q.c6o,size,pos]
 have hw':ord ν=6:=by simpa[ν,ad8] using hw
 refine Or.inl ⟨ν,hf,(hmin x hx hw).trans hν.ge,hν.le.trans (by omega),?_⟩
 intro i
 exact c7K hu' (Finsupp.erase_same ..) hw' hu (c2W H ν) hf (hm i) hmin
include E in
theorem cfd(hdata:dej (aSW ρ) (word ρ fam) 132178 178276)
  (hH:H≠0)(hu:Raw.index H=7)(hd:H.totalDegree≤8)
  (hl:altitude 132178 H≤(H.totalDegree+7)*178276+11*H.totalDegree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  (ce9 H.totalDegree).cfM (altitude 132178 H) (∑i,μ i):=by
 by_cases hmin:∀x∈H.support,ord x=7→5≤c2Q.size (c2Q.pos x)
 · obtain⟨t,_,ht,_,_,hs⟩:=c2Q.dew (Or.inr rfl) hu hH
    (aTl ρ) IRSProfile.card_index hm 132178 hmin
   change 2*(∑i,μ i)+262144*5+3*132178*t≤3*altitude 132178 H+2*262144*t at hs
   simp only[ce9,cfI.cfM]
   omega
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ad8] at hw
 simp only[c2Q.size,c2Q.pos] at hz
 have hn:3≤ν.degree∧ν.degree≤4:=by simp[ν,adW];omega
 have hw':ord ν=7:=by simpa[ν,ad8] using hw
 exact deA (E:=E) hdata hf hd (Or.inr ⟨hn.1,hn.2,rfl⟩)
  (db4 (Or.inr rfl) (Finsupp.erase_same ..) hw' hu hf hm)
theorem dey:c5K.Profile 132178 5 9 7 7 44 6500000:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨44,0,92,3,by decide+kernel⟩
 · exact⟨7,0,53,1,by decide+kernel⟩
 · exact⟨44,0,425,7,by decide+kernel⟩
 · exact⟨44,0,653,9,by decide+kernel⟩
variable{n:ℕ}
include E in
theorem deC(hdata:dej (aSW ρ) (word ρ fam) 132178 178276)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤8)
  (hn:2≤ν.degree)(hn':ν.degree≤5)
  (hν:ν 0=0)(hw:ord ν=5)(hu:Raw.index H=5)
  (hmin:∀x∈H.support,ord x=5→min ν.degree 4≤c2Q.size (c2Q.pos x))
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  (ce9 H.totalDegree).cfM (altitude 132178 H) (∑i,μ i):=by
 have hv (i:I):=c2Q.deu hν hw hu (c2W H ν) hf (hm i)
  (show 2≤min ν.degree 4 by omega) (min_le_right ..) hmin
 by_cases h₂:ν.degree=2
 · refine deA (E:=E) hdata hf hd (u:=6) (Or.inl ⟨h₂,rfl⟩) ?_
   intro i
   have hl:=(hv i).2.1
   rw[h₂] at hl
   refine⟨(hv i).1,?_⟩
   rw[h₂]
   exact hl
 let t:=min ν.degree 4
 let v:=3*c2Q.c7h t
 have he:(v+2)/3=c2Q.c7h t:=by unfold v;omega
 have hr:c2R (aSW ρ) (word ρ fam) μ H ν v:=by
  intro i
  refine⟨(hv i).1,?_⟩
  rw[he]
  exact(hv i).2.1
 have h₁:=c5K.deD E (aTl ρ) IRSProfile.card_index dey hf (by omega)
  (hdata.ce5 (aTl ρ) IRSProfile.card_index (by decide) (by decide) _)
  (by decide) hr (fun i=>(hv i).2.2)
 rw[he] at h₁
 change 30*(∑i,μ i)+(7*c2Q.c7h t+7*t)*262144+44*(132178*H.totalDegree)
  ≤ 44*altitude 132178 H+30*ν.degree*262144+6500000*(H.totalDegree-ν.degree) at h₁
 have hl:=dem hf
 have hc:(t=3∧ν.degree=3∧c2Q.c7h t=2) ∨
   (t=4∧c2Q.c7h t=3):=by unfold c2Q.c7h t;split<;>omega
 simp only[ce9,cfI.cfM]
 omega
include E in
theorem cfb(hdata:dej (aSW ρ) (word ρ fam) 132178 178276)
  (hH:H≠0)(hu:Raw.index H=5)(hd:H.totalDegree≤8)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  (ce9 H.totalDegree).cfM (altitude 132178 H) (∑i,μ i):=by
 let s:=H.support.filter (fun x=>ord x=5)
 have hs:s.Nonempty:=by
  obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hH) ord
  exact⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨x,hx,hmin⟩:=s.exists_min_image (fun x=>c2Q.size (c2Q.pos x)) hs
 obtain⟨hx',hw⟩:=mem_filter.mp hx
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx'
 have hw':ord ν=5:=by simpa[ν,ad8] using hw
 have hn:ν.degree=c2Q.size (c2Q.pos x):=by
  simp[ν,adW,c2Q.size,c2Q.pos]
 have hh:2≤ν.degree∧ν.degree≤5:=by
  rw[ad8] at hw
  rw[hn]
  simp only[c2Q.size,c2Q.pos]
  omega
 refine deC (E:=E) hdata hf hd hh.1 hh.2 (Finsupp.erase_same ..) hw' hu ?_ hm
 intro y hy hg
 exact(min_le_left ..).trans (hn.le.trans (hmin _ (mem_filter.mpr ⟨hy,hg⟩)))
end aaa.adI.bFY
end
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 bFY abk.asb
open scoped Classical Pointwise
variable{b u q:ℕ}
namespace bFY
theorem simple(hu:u=5∨u=6∨u=7)(hb:b≤8)
  (hp:Quote (118040^2) b u 335 145 (1000000000000*q+1))
  (x:ce1)
  (hx:x.check b u (1000000000000*q+1) (132178*b) ((b+u)*178276+11*b) (ce9 b)=true):
  ceZ b u q:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf g hH fit h₁ h₂
 subst b u
 by_contra! he
 apply(not_lt_of_ge (Nat.cast_le.mpr he:((1000000000000*q+1:ℕ):ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H
 · exact(bF4.aTt ha hf g fit ht).trans_lt hp.basic
 have hl:=(lt_of_not_ge ht).le
 have hwide:=(bF4.ce7 H).trans (Nat.add_le_add_right hl _)
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 refine ce6 ha hf g hH fit hl hm hx (aFu _ ha.prime.ne_zero) hwide ?_
 have hd:=ce4 ρ fit
 rcases hu with hz|hz|hz
 · exact cfb (E:=E) hd ha.prime.ne_zero hz hb hm
 · rw[hz] at hwide
   exact cfa (E:=E) ce8 hd ha.prime.ne_zero hz hb hwide hm
 rw[hz] at hwide
 exact cfd (E:=E) hd ha.prime.ne_zero hz hb hwide hm
end bFY
end aaa.adI
end
end
section
namespace aaa.adI.bFY
theorem ceE:ceZ 6 5 239:=
 simple Dp Dp Kq ⟨300,132,229,9981075,100922826⟩ Kq
theorem ceI:ceZ 7 5 282:=
 simple Dp Dp Kq ⟨500,220,378,78110632,744938193⟩ Kq
theorem ceu:ceZ 2 6 407:=
 simple Dp Dp Kq ⟨140,58,111,383413,5903515⟩ Kq
theorem cev:ceZ 3 6 424:=
 simple Dp Dp Kq ⟨180,72,141,963639,14727984⟩ Kq
theorem cey:ceZ 4 6 440:=
 simple Dp Dp Kq ⟨180,86,141,1542808,19115806⟩ Kq
theorem ceB:ceZ 5 6 457:=
 simple Dp Dp Kq ⟨260,114,201,5429705,70410872⟩ Kq
theorem ceF:ceZ 6 6 473:=
 simple Dp Dp Kq ⟨340,149,260,16060807,197643762⟩ Kq
theorem ceJ:ceZ 7 6 503:=
 simple Dp Dp Kq ⟨534,233,404,98310331,1145054622⟩ Kq
theorem ceO:ceZ 8 6 2502:=
 simple Dp Dp Kq ⟨2654,1114,1977,55611733118,619559938193⟩ Kq
theorem cew:ceZ 3 7 803:=
 simple Dp Dp Kq ⟨180,86,142,1511537,22362866⟩ Kq
theorem cez:ceZ 4 7 831:=
 simple Dp Dp Kq ⟨260,104,201,4133388,71042801⟩ Kq
theorem ceC:ceZ 5 7 858:=
 simple Dp Dp Kq ⟨300,126,231,8466092,133366334⟩ Kq
theorem ceG:ceZ 6 7 885:=
 simple Dp Dp Kq ⟨380,174,291,28019176,379730086⟩ Kq
theorem ceK:ceZ 7 7 913:=
 simple Dp Dp Kq ⟨580,255,439,138618498,1869542399⟩ Kq
theorem ceP:ceZ 8 7 2382:=
 simple Dp Dp Kq ⟨1540,646,1151,6228768218,82911564313⟩ Kq
end aaa.adI.bFY
end
section
noncomputable section
namespace aaa.bF1.c5K
open ce2.ce0 Polynomial Finset
open scoped Classical
open aaa.adI abk.Geometry abk.agR abk.asb
open aeP Raw aae
variable{k:Type} [Field k][CharP k 2130706433]{ι:Type} [Fintype ι]{pin msg:ι→k}
 {H:ahI k}{ν:Shape}{u t:ℕ}{μ:ι→ℕ}
theorem c7J(hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)
  (hH:Raw.index H=u)(hf:fiber H ν≠0)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))(ht:3≤t)(ht':t≤5)
  (hmin:∀x∈H.support,ord x=u→t≤c2Q.size (c2Q.pos x)):
  ∀i,2*μ i+t≤2*ν.degree+mid (pin i) (msg i) (fiber H ν):=by
 intro i
 obtain⟨j,hj,he⟩:=c5O hf (pin i) (msg i)
 have hs:=(c2Q.c8a hu hν hw hH (c2W H ν) (hm i) hj ht ht' hmin).2.2
 omega
end aaa.bF1.c5K
end
end
section
namespace aaa.adI.c2Q
open Finset
def t3Q:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 7,0,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,5,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,5,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,5,(3,2,0),t=>if t=0 then -252 else if t=1 then -92 else if t=8 then -52 else if t=2 then -22 else if t=32 then -52 else if t=9 then -10 else if t=33 then -10 else if t=4 then 2 else 0
 | 7,1,5,(4,0,1),t=>if t=0 then 42 else if t=1 then 32 else if t=8 then 12 else if t=2 then 17 else if t=32 then 12 else if t=9 then 7 else if t=3 then 6 else if t=33 then 5 else if t=10 then 2 else if t=4 then 1 else 0
 | 7,1,5,(5,1,0),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -32 else if t=2 then -8 else if t=32 then -32 else if t=9 then -4 else if t=33 then -4 else 0
 | 7,1,5,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,3,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -16 else if t=2 then -16 else if t=32 then -12 else if t=9 then -12 else if t=3 then -12 else if t=16 then -8 else if t=33 then -8 else if t=10 then -8 else if t=4 then -8 else if t=40 then -4 else if t=17 then -4 else if t=34 then -4 else if t=11 then -4 else if t=5 then -4 else 0
 | 7,5,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -20 else if t=2 then -16 else if t=32 then -20 else if t=9 then -16 else if t=3 then -12 else if t=16 then -16 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -16 else if t=17 then -12 else if t=34 then -12 else if t=11 then -8 else if t=5 then -4 else if t=64 then -16 else if t=24 then -12 else if t=41 then -12 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | _,_,_,_,_=>0
def t3N(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (t3Q u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem t3R:t3N 7 0 5 4=true:=by decide+kernel
theorem t3S:t3N 7 1 5 3=true:=by decide+kernel
theorem t3T:t3N 7 3 7 2=true:=by decide+kernel
theorem t3U:t3N 7 5 7 1=true:=by decide+kernel
theorem t3O{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:t3N u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (t3Q u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem t3P[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:t3N u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=t3O hu h₀ hn hr
 have h₁:=c6r hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
theorem db7[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=7)(hH:Raw.index H=7)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x))
  (hn:5≤n):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+4≤ν.degree+2*z+j∧(7≤n→2*m+6≤2*(ν.degree+j)+3*z):=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:t3N 7 k t r=true)
   (hr:r≤7)(he':z=k):m+r≤ν.degree+z+j:=
  t3P (Or.inr rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have h₀:=c8a (Or.inr rfl) hν hw hH he hm hj (n:=5)
  (by decide) (by decide) (fun x h h'=>hn.trans (hmin x h h'))
 change m+4≤ν.degree+2*z+j∧(7≤n→2*m+6≤2*(ν.degree+j)+3*z)
 by_cases h:z=0
 · have:=hh 0 4 5 hn t3R (by decide) h
   omega
 by_cases h:z=1
 · have:=hh 1 3 5 hn t3S (by decide) h
   omega
 by_cases h:z=3∧7≤n
 · have:=hh 3 2 7 h.2 t3T (by decide) h.1
   omega
 by_cases h:z=5∧7≤n
 · have:=hh 5 1 7 h.2 t3U (by decide) h.1
   omega
 omega
open aaa.bF1 ce2.ce0
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem deE[CharP k 2130706433](hν:ν 0=0)(hw:ord ν=7)
  (hH:Raw.index H=7)(hf:fiber H ν≠0)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))(hn:5≤n)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x)):
  c2R pin msg μ H ν 10 ∧
  (7≤n→ ∀i,2*μ i+6≤2*ν.degree+c5K.mid (pin i) (msg i) (fiber H ν)):=by
 constructor
 · intro i
   refine⟨(db4 (Or.inr rfl) hν hw hH hf hm i).1,?_⟩
   obtain⟨j,hj,he⟩:=c5L hf (pin i) (msg i) 2
   have hs:=(db7 hν hw hH (c2W H ν) (hm i) hj hmin hn).1
   rw[he]
   omega
 intro hn' i
 obtain⟨j,hj,he⟩:=c5K.c5O hf (pin i) (msg i)
 have hs:=(db7 hν hw hH (c2W H ν) (hm i) hj hmin hn).2 hn'
 omega
end aaa.adI.c2Q
end
end
section
noncomputable section
namespace aaa.adI.c7E
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:ahI k)(n:ℕ):=
 ∀x∈H.support,ord x=7→n≤c2Q.size (c2Q.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=7):
  ∃ν:Shape,ν 0=0∧ord ν=7∧fiber H ν≠0 ∧
   3≤ν.degree∧ν.degree≤7∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=7:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=7)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ad8] at hv
 refine⟨?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
def c7C(n:ℕ):=if n≤4 then 7 else 10
def c7D(n:ℕ):=if n=7 then 6 else min n 5
theorem ae1(hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  c2R (aSW ρ) (word ρ fam) μ H ν (c7C ν.degree) ∧
  ∀i,2*μ i+c7D ν.degree≤2*ν.degree+c5K.mid (aSW ρ i) (word ρ fam i) (fiber H ν):=by
 have hv:=c5K.c7J (Or.inr rfl) hν hw hu hf hm (t:=min ν.degree 5)
  (by omega) (by omega) (fun y hy hz=>(min_le_left ..).trans (hmin y hy hz))
 unfold c7C c7D
 split
 next hs=>
  rw[if_neg (by omega)]
  exact⟨db4 (Or.inr rfl) hν hw hu hf hm,hv⟩
 next hs=>
  have hj:=c2Q.deE hν hw hu hf hm (by omega) hmin
  refine⟨hj.1,?_⟩
  split
  · exact hj.2 (by omega)
  exact hv
end aaa.adI.c7E
end
noncomputable section
namespace aaa.adI.c7A
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:ahI k)(n:ℕ):=
 ∀x∈H.support,ord x=5→n≤c2Q.size (c2Q.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=5):
  ∃ν:Shape,ν 0=0∧ord ν=5∧fiber H ν≠0 ∧
   2≤ν.degree∧ν.degree≤5∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=5:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=5)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ad8] at hv
 refine⟨?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
def c7C(n:ℕ):=3*c2Q.c7h (min n 4)
def c7D(n:ℕ):=min n 4
theorem ae1(hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  c2R (aSW ρ) (word ρ fam) μ H ν (c7C ν.degree) ∧
  ∀i,2*μ i+c7D ν.degree≤2*ν.degree+c5K.mid (aSW ρ i) (word ρ fam i) (fiber H ν):=by
 have h (i:I):=c2Q.deu hν hw hu (c2W H ν) hf (hm i)
  (show 2≤min ν.degree 4 by omega) (min_le_right ..)
  (fun x hx hz=>(min_le_left ..).trans (hmin x hx hz))
 have he:(c7C ν.degree+2)/3=c2Q.c7h (min ν.degree 4):=by unfold c7C;omega
 refine⟨fun i=>⟨(h i).1,?_⟩,fun i=>(h i).2.2⟩
 rw[he]
 exact(h i).2.1
end aaa.adI.c7A
end
end
section
namespace aaa.adI.c2Q
open Finset
def dci:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 7,0,4,(1,3,0),t=>if t=0 then 28 else if t=1 then 20 else if t=2 then 12 else if t=3 then 4 else 0
 | 7,0,4,(2,1,1),t=>if t=0 then 84 else if t=1 then 36 else if t=8 then 16 else if t=2 then 8 else if t=9 then 4 else 0
 | 7,0,4,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,4,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,4,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,4,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,5,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,5,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,6,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,6,(7,0,0),t=>if t=0 then 4 else 0
 | 7,0,7,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,5,6,(5,1,0),t=>if t=0 then -28 else if t=1 then -24 else if t=8 then -24 else if t=2 then -20 else if t=32 then -24 else if t=9 then -20 else if t=3 then -16 else if t=16 then -20 else if t=33 then -20 else if t=10 then -16 else if t=4 then -12 else if t=40 then -20 else if t=17 then -16 else if t=34 then -16 else if t=11 then -12 else if t=5 then -8 else if t=64 then -20 else if t=24 then -16 else if t=41 then -16 else if t=18 then -12 else if t=35 then -12 else if t=12 then -8 else if t=6 then -4 else 0
 | 7,5,6,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -20 else if t=2 then -16 else if t=32 then -20 else if t=9 then -16 else if t=3 then -12 else if t=16 then -16 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -16 else if t=17 then -12 else if t=34 then -12 else if t=11 then -8 else if t=5 then -4 else if t=64 then -16 else if t=24 then -12 else if t=41 then -12 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | 7,6,7,(7,0,0),t=>if t=0 then 4 else if t=1 then 4 else if t=8 then 4 else if t=2 then 4 else if t=32 then 4 else if t=9 then 4 else if t=3 then 4 else if t=16 then 4 else if t=33 then 4 else if t=10 then 4 else if t=4 then 4 else if t=40 then 4 else if t=17 then 4 else if t=34 then 4 else if t=11 then 4 else if t=5 then 4 else if t=64 then 4 else if t=24 then 4 else if t=41 then 4 else if t=18 then 4 else if t=35 then 4 else if t=12 then 4 else if t=6 then 4 else 0
 | _,_,_,_,_=>0
def dcf(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (dci u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem db8:dcf 7 0 4 4=true :=Kq
theorem db9:dcf 7 0 5 5=true :=Kq
theorem dca:dcf 7 0 6 6=true :=Kq
theorem dcb:dcf 7 0 7 7=true :=Kq
theorem dcc:dcf 7 1 7 4=true :=Kq
theorem dcd:dcf 7 5 6 1=true :=Kq
theorem dce:dcf 7 6 7 1=true :=Kq
theorem dcg{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:dcf u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (dci u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem dch[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:dcf u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=dcg hu h₀ hn hr
 have h₁:=c6r hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
open ce2.ce0
theorem c7G[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=7)(hH:Raw.index H=7)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x))
  (hn:3≤n)(hn':n≤7):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+(if n=6 then 5 else if n=7 then 6 else n)≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:dcf 7 k t r=true)
   (hr:r≤7)(he':z=k):m+r≤ν.degree+z+j:=
  dch (Or.inr rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have h₀:=c8a (Or.inr rfl) hν hw hH he hm hj (n:=min n 5)
  (by omega) (by omega) (fun x h h'=>(min_le_left ..).trans (hmin x h h'))
 have h₁ (h:5≤n):=db7 hν hw hH he hm hj hmin h
 change m+(if n=6 then 5 else if n=7 then 6 else n)≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 by_cases hz:z=0
 · have h₄:=hh 0 4 4
   have h₅:=hh 0 5 5
   have h₆:=hh 0 6 6
   have h₇:=hh 0 7 7
   by_cases hn₇:7≤n
   · have:=h₇ hn₇ dcb Dp hz
     split_ifs<;>omega
   by_cases hn₆:6≤n
   · have:=h₆ hn₆ dca Dp hz
     split_ifs<;>omega
   by_cases hn₅:5≤n
   · have:=h₅ hn₅ db9 Dp hz
     split_ifs<;>omega
   by_cases hn₄:4≤n
   · have:=h₄ hn₄ db8 Dp hz
     split_ifs<;>omega
   split_ifs<;>omega
 by_cases hn₅:5≤n
 · have ht:=h₁ hn₅
   by_cases h:z=1∧7≤n
   · have:=hh 1 4 7 h.2 dcc Dp h.1
     split_ifs<;>omega
   by_cases h:z=5∧6≤n
   · have:=hh 5 1 6 h.2 dcd Dp h.1
     split_ifs<;>omega
   by_cases h:z=6∧7≤n
   · have:=hh 6 1 7 h.2 dce Dp h.1
     split_ifs<;>omega
   split_ifs<;>omega
 split_ifs<;>omega
end aaa.adI.c2Q
end
end
section
namespace aaa.adI.c2Q
open Finset
def j8j:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 5,0,5,(5,0,0),t=>if t=0 then 4 else 0
 | 5,4,5,(5,0,0),t=>if t=0 then 4 else if t=1 then 4 else if t=8 then 4 else if t=2 then 4 else if t=32 then 4 else if t=9 then 4 else if t=3 then 4 else if t=16 then 4 else if t=33 then 4 else if t=10 then 4 else if t=4 then 4 else 0
 | _,_,_,_,_=>0
def j8e(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (j8j u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem j8g:j8e 5 0 5 5=true:=by decide+kernel
theorem j8h:j8e 5 4 5 1=true:=by decide+kernel
theorem j8f{u k n r:ℕ}(hu:u=5)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:j8e u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (j8j u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem j8i[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=5)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:j8e u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=j8f hu h₀ hn hr
 have h₁:=c6r (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
end aaa.adI.c2Q
end
end
section
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
open ce2.ce0 bF1.c5K
open bF1.bGQ
theorem j8O[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z ∧
  m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:j71 5 l p r=true) (hp:p≤n) (hr:r≤5)
   (hx:z≤l∨5≤l):m+r≤ν.degree+z+j:=
  j8b rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 have top {l r:ℕ} (ht:j8e 5 l 5 r=true) (hp:5≤n) (hr:r≤5)
   (hx:z≤l):m+r≤ν.degree+z+j:=
  j8i rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr (Or.inl hx)
 change m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 have hb:=liftRow j8a hn Dp (by omega)
 by_cases hz:z=0
 · by_cases h5:n=5
   · have h:=top j8g (by omega) Dp (by omega)
     omega
   by_cases h4:n=4
   · have h:=liftRow j75 (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow j74 (by omega) Dp (by omega)
     omega
   have h:=liftRow j73 hn Dp (by omega)
   omega
 by_cases h1:z=1
 · by_cases h4:4≤n
   · have h:=liftRow j77 (by omega) Dp (by omega)
     omega
   have h:=liftRow j76 hn Dp (by omega)
   omega
 by_cases h5:n=5∧z≤4
 · have h:=top j8h (by omega) Dp (by omega)
   omega
 by_cases h4:n=4∧z≤3
 · have h:=liftRow j79 (by omega) Dp (by omega)
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow j78 (by omega) Dp (by omega)
   omega
 omega
theorem c7Q[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:ajj α β H m)
  (hn:2≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  m+min n 4≤ν.degree+level α β 3 h∧3*m+n≤3*ν.degree+narrow α β h ∧
  m+n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=c5L hne α β 3
   rw[hh,←add_assoc ν.degree]
   exact(j8O hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,hh⟩:=c5P hne α β
   rw[hh]
   have hz:=(j8O hν hw hH he hm hj hn hn' hmin).2.1
   omega
 obtain⟨j,hj,hh⟩:=c5L hne α β 4
 rw[hh,←add_assoc ν.degree]
 exact(j8O hν hw hH he hm hj hn hn' hmin).2.2
end aaa.adI.c2Q
end
end
section
namespace aaa.adI.c2Q
open Finset
def fQ9:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,5,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,5,(6,0,0),t=>if t=0 then 4 else 0
 | 6,1,5,(4,1,0),t=>if t=0 then -50 else if t=1 then -10 else if t=8 then -10 else
   if t=2 then 2 else if t=32 then -10 else if t=3 then 2 else 0
 | 6,1,5,(6,0,0),t=>if t=0 then -20 else if t=1 then -4 else if t=8 then -4 else
   if t=32 then -4 else 0
 | _,_,_,_,_=>0
def fQ8(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (fQ9 u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem c8b{z:ℕ}(hz:z≤1):fQ8 6 z 5 (4-z)=true:=by
 interval_cases z<;>decide+kernel
theorem fQ7{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:fQ8 u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (fQ9 u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem c7Y[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:fQ8 u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=fQ7 hu h₀ hn hr
 have h₁:=c6r hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
end aaa.adI.c2Q
end
end
section
noncomputable section
namespace aaa.bF1
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aaa.adI aeP Raw aae c2Q ce2.ce0
open scoped Classical Pointwise
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]{pin msg:ι→k}
 {μ:ι→ℕ}{H:ahI k}{ν:Shape}
theorem c7I(hν:ν 0=0)(hw:ord ν=6)(hH:Raw.index H=6)
  (hne:fiber H ν≠0)
  (hm:∀i,ajj (pin i) (msg i) H (μ i))
  (hmin:∀x∈H.support,ord x=6→5≤size (pos x)):c2R pin msg μ H ν 10:=by
 intro i
 have hu:6=6∨6=7:=Or.inl rfl
 refine⟨(c7K hu hν hw hH (c2W H ν) hne (hm i)
  (fun x hx h=>(by omega:3≤5).trans (hmin x hx h))).1,?_⟩
 obtain⟨j,hj,he⟩:=c5L hne (pin i) (msg i) 2
 rw[he]
 let z:=Polynomial.rootMultiplicity (pin i)
  ((Polynomial.taylor (Polynomial.C (msg i)) (fiber H ν)).coeff j)
 change μ i+4≤ν.degree+(2*z+j)
 have hh:=(c8a hu hν hw hH (c2W H ν) (hm i) hj
  (by decide:3≤5) le_rfl hmin).2.2
 change 2*μ i+5≤2*(ν.degree+j)+3*z at hh
 by_cases hz:z≤1
 · have h₀:=c7Y hu hν hw hH (c2W H ν) (hm i) hj hmin
    (c8b hz) (by omega)
   change μ i+(4-z)≤ν.degree+z+j at h₀
   omega
 omega
end aaa.bF1
end
end
section
namespace aaa.adI.c2Q
open Finset
def c7W:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,4,(2,2,0),t=>if t=0 then 36 else if t=1 then 16 else if t=2 then 4 else 0
 | 6,0,4,(3,0,1),t=>if t=0 then 24 else if t=1 then 4 else if t=8 then 4 else 0
 | 6,0,4,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,4,(6,0,0),t=>if t=0 then 4 else 0
 | 6,0,5,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,5,(6,0,0),t=>if t=0 then 4 else 0
 | 6,0,6,(6,0,0),t=>if t=0 then 4 else 0
 | 6,5,6,(6,0,0),_=> -4
 | _,_,_,_,_=>0
def c7V(u k n ajE:ℕ):Bool:=
 c7z.all fun v=>if wt v=u∧n≤size v then
  c7z.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-ajE) (c7W u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem c7R:c7V 6 0 4 4=true:=by decide+kernel
theorem c7S:c7V 6 0 5 5=true:=by decide+kernel
theorem c7T:c7V 6 0 6 6=true:=by decide+kernel
theorem c7U:c7V 6 5 6 1=true:=by decide+kernel
theorem c7Z{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:c7V u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (c7W u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (c7n (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (c7n (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end aaa.adI.c2Q
noncomputable section
namespace aaa.adI.c2Q
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:ahI k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => ce2.ce0.Biv k
variable{n r:ℕ}
theorem c7X[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:c7V u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(c6p ν).trans hw
 obtain⟨G,hg,hG⟩:=aHN α (aF7.mpr ⟨le_rfl,hH.le⟩)
 have hh:aGg α^(m+u)∣aHn α β (aH2 α 0 G):=by
  rw[hG,map_mul,map_pow,aGg,aHo,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[asp hg hG _ (by rw[c6m,h₀]),c6m,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←c6p,c6m,h₀]
  simpa only[c6m] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=c7Z hu h₀ hn hr
 have h₁:=c6r hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=c6q hf (aIZ hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (c6u (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=c6o ν
 change m+r≤ν.degree+z+j
 omega
theorem c7P[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=6)(hH:Raw.index H=6)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:ajj α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=6→n≤size (pos x))
  (hn:3≤n)(hn':n≤6):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+min n 5≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:c7V 6 k t r=true)
   (hr:r≤6)(he':z=k):m+r≤ν.degree+z+j:=
  c7X (Or.inl rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have hs:=c8a (Or.inl rfl) hν hw hH he hm hj (n:=min n 5)
  (by omega) (by omega) (fun x h h'=>(min_le_left ..).trans (hmin x h h'))
 change m+min n 5≤ν.degree+3*z+j ∧
  3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 by_cases hz:z=0
 · have h₄:=hh 0 4 4
   have h₅:=hh 0 5 5
   have h₆:=hh 0 6 6
   by_cases hn₆:6≤n
   · have:=h₆ hn₆ c7T (by decide) hz
     omega
   by_cases hn₅:5≤n
   · have:=h₅ hn₅ c7S (by decide) hz
     omega
   by_cases hn₄:4≤n
   · have:=h₄ hn₄ c7R (by decide) hz
     omega
   omega
 by_cases hz':z=1∧5≤n
 · have:=c7Y (Or.inl rfl) hν hw hH he hm hj
    (fun x h h'=>hz'.2.trans (hmin x h h')) (c8b hz'.1.le) (by omega)
   omega
 by_cases h:z=5∧6≤n
 · have:=hh 5 1 6 h.2 c7U (by decide) h.1
   omega
 omega
end aaa.adI.c2Q
end
end
section
noncomputable section
namespace aaa.adI.c7E
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
open ce2.ce0
def c7M(n:ℕ):=if n=6 then 5 else if n=7 then 6 else n
theorem c7H(hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)(hn':ν.degree≤7)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  (∀i,μ i+c7M ν.degree≤ν.degree+level (aSW ρ i) (word ρ fam i) 3 (fiber H ν)) ∧
  (∀i,3*μ i+ν.degree≤3*ν.degree+bGQ.narrow (aSW ρ i) (word ρ fam i) (fiber H ν)) ∧
  (∀i,μ i+ν.degree≤ν.degree+level (aSW ρ i) (word ρ fam i) 4 (fiber H ν)):=by
 refine⟨?_,?_,?_⟩
 · intro i
   obtain⟨j,hj,he⟩:=c5L hf (aSW ρ i) (word ρ fam i) 3
   have h:=(c2Q.c7G hν hw hu (c2W H ν) (hm i) hj hmin hn hn').1
   unfold c7M
   rw[he]
   omega
 · intro i
   obtain⟨j,hj,he⟩:=bGQ.c5P hf (aSW ρ i) (word ρ fam i)
   have h:=(c2Q.c7G hν hw hu (c2W H ν) (hm i) hj hmin hn hn').2.1
   rw[he]
   omega
 intro i
 obtain⟨j,hj,he⟩:=c5L hf (aSW ρ i) (word ρ fam i) 4
 have h:=(c2Q.c7G hν hw hu (c2W H ν) (hm i) hj hmin hn hn').2.2
 rw[he]
 omega
def c7L(a r p o f g:ℕ):=a+r+2*p+o+3*f+g
def c7N(b n a r p o f g w c:ℕ):cfI:=
 ⟨c7L a r p o f g,(r*((c7C n+2)/3)+p*c7D n+o*c7M n+f*n+g*n)*262144+w*(132178*b),
  w,c7L a r p o f g*n*262144+c*(b-n)⟩
include E in
theorem c7O{a r p o f g w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)(hn':ν.degree≤7)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (h:bGQ.Net 132178 d a r p o f g w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν))
  (hc:w*132178≤c):
  (c7N H.totalDegree ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=ae1 hν hw hf hu hn hmin hm
 obtain⟨h₃,h₄,h₅⟩:=c7H hν hw hf hu hn hn' hmin hm
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc
  h₁ h₂ h₃ h₄ h₅
 simp only[c7N,c7L,cfI.cfM,add_assoc]
 simpa only[add_assoc] using ht
end aaa.adI.c7E
end
noncomputable section
namespace aaa.adI.c7F
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:ahI k)(n:ℕ):=
 ∀x∈H.support,ord x=6→n≤c2Q.size (c2Q.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=6):
  ∃ν:Shape,ν 0=0∧ord ν=6∧fiber H ν≠0 ∧
   2≤ν.degree∧ν.degree≤6∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=6:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=6)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>c2Q.size (c2Q.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=c2Q.size (c2Q.pos y):=by
  simp[adW,c2Q.size,c2Q.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ad8] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (c2Q.size (c2Q.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ad8] at hv
 refine⟨?_,?_,hr⟩<;>simp only[c2Q.size,c2Q.pos]<;>omega
def c7C(n:ℕ):=if n≤4 then 7 else 10
def c7D(n:ℕ):=min n 5
theorem ae1(hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)(hn:3≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  c2R (aSW ρ) (word ρ fam) μ H ν (c7C ν.degree) ∧
  ∀i,2*μ i+c7D ν.degree≤2*ν.degree+c5K.mid (aSW ρ i) (word ρ fam i) (fiber H ν):=by
 have hv:=c5K.c7J (Or.inl rfl) hν hw hu hf hm (t:=min ν.degree 5)
  (by omega) (by omega) (fun y hy hz=>(min_le_left ..).trans (hmin y hy hz))
 refine⟨?_,hv⟩
 unfold c7C
 split
 · exact fun i=>c2Q.c7K (Or.inl rfl) hν hw hu (c2W H ν) hf (hm i)
    (fun y hy h=>hn.trans (hmin y hy h))
 · exact bF1.c7I hν hw hu hf hm (fun y hy h=>(by omega:5≤ν.degree).trans (hmin y hy h))
open ce2.ce0
def c7M(n:ℕ):=min n 5
theorem c7H(hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)(hn:3≤ν.degree)(hn':ν.degree≤6)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  (∀i,μ i+c7M ν.degree≤ν.degree+level (aSW ρ i) (word ρ fam i) 3 (fiber H ν)) ∧
  (∀i,3*μ i+ν.degree≤3*ν.degree+bGQ.narrow (aSW ρ i) (word ρ fam i) (fiber H ν)) ∧
  (∀i,μ i+ν.degree≤ν.degree+level (aSW ρ i) (word ρ fam i) 4 (fiber H ν)):=by
 refine⟨?_,?_,?_⟩
 · intro i
   obtain⟨j,hj,he⟩:=c5L hf (aSW ρ i) (word ρ fam i) 3
   have h:=(c2Q.c7P hν hw hu (c2W H ν) (hm i) hj hmin hn hn').1
   unfold c7M
   rw[he]
   omega
 · intro i
   obtain⟨j,hj,he⟩:=bGQ.c5P hf (aSW ρ i) (word ρ fam i)
   have h:=(c2Q.c7P hν hw hu (c2W H ν) (hm i) hj hmin hn hn').2.1
   rw[he]
   omega
 intro i
 obtain⟨j,hj,he⟩:=c5L hf (aSW ρ i) (word ρ fam i) 4
 have h:=(c2Q.c7P hν hw hu (c2W H ν) (hm i) hj hmin hn hn').2.2
 rw[he]
 omega
def c7L(a r p o f g:ℕ):=a+r+2*p+o+3*f+g
def c7N(b n a r p o f g w c:ℕ):cfI:=
 ⟨c7L a r p o f g,(r*((c7C n+2)/3)+p*c7D n+o*c7M n+f*n+g*n)*262144+w*(132178*b),
  w,c7L a r p o f g*n*262144+c*(b-n)⟩
include E in
theorem c7O{a r p o f g w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)(hn:3≤ν.degree)(hn':ν.degree≤6)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (h:bGQ.Net 132178 d a r p o f g w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν))
  (hc:w*132178≤c):
  (c7N H.totalDegree ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=ae1 hν hw hf hu hn hmin hm
 obtain⟨h₃,h₄,h₅⟩:=c7H hν hw hf hu hn hn' hmin hm
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc
  h₁ h₂ h₃ h₄ h₅
 simp only[c7N,c7L,cfI.cfM,add_assoc]
 simpa only[add_assoc] using ht
end aaa.adI.c7F
end
noncomputable section
namespace aaa.adI.c7B
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f t w c:ℕ}
open c7A
def bar(b n a r p o f t w c:ℕ):cfI:=
 ⟨a+r+2*p+o+3*f+t,(r*((c7C n+2)/3)+p*c7D n+o*min n 4+f*n+t*n)*262144+w*(132178*b),w,
  (a+r+2*p+o+3*f+t)*n*262144+c*(b-n)⟩
include E in
theorem pay{a r p o f t w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)(hn':ν.degree≤5)
  (hmin:minOrder H ν.degree)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (h:bGQ.Net 132178 d a r p o f t w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f t w c (fiber H ν))
  (hc:w*132178≤c):
  (bar H.totalDegree ν.degree a r p o f t w c).cfM (altitude 132178 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=ae1 hν hw hf hu hn hmin hm
 have hx (i:I):=c2Q.c7Q hν hw hu (c2W H ν) hf (hm i) hn hn' hmin
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc h₁ h₂
  (fun i=>(hx i).1) (fun i=>(hx i).2.1) (fun i=>(hx i).2.2)
 simp only[bar,cfI.cfM,add_assoc]
 simpa only[add_assoc] using ht
end aaa.adI.c7B
end
end
section
noncomputable section
namespace aaa.adI.cdo
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
open ce2.ce0
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f g w c u:ℕ}
def norm(a r p o f g:ℕ):=a+r+2*p+o+3*f+g
def db5(b n a r p o f g w c:ℕ):cfI:=
 ⟨norm a r p o f g,(r*2+p*2+o*2+f*2+g*2)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def bar(b u n a r p o f g w c:ℕ):cfI:=
 if u=5 then c7B.bar b n a r p o f g w c
 else if u=7 then c7E.c7N b n a r p o f g w c
 else if n=2 then db5 b n a r p o f g w c
 else c7F.c7N b n a r p o f g w c
theorem extra{P:ce2.ce0.Biv k}{α β:k}{m:ℕ}(hf:P≠0)
  (h:m≤n+level α β 1 P∧m+2≤n+level α β 2 P):
  2*m+2≤2*n+c5K.mid α β P∧m+2≤n+level α β 3 P ∧
  3*m+2≤3*n+bGQ.narrow α β P∧m+2≤n+level α β 4 P:=by
 refine⟨?_,?_,?_,?_⟩
 · obtain⟨i,hi,he⟩:=c5K.c5O hf α β
   have h₁:=db3 hi α 1
   have h₂:=db3 hi α 2
   omega
 · obtain⟨i,hi,he⟩:=c5L hf α β 3
   have h₂:=db3 hi α 2
   omega
 · obtain⟨i,hi,he⟩:=bGQ.c5P hf α β
   have h₁:=db3 hi α 1
   have h₂:=db3 hi α 2
   omega
 obtain⟨i,hi,he⟩:=c5L hf α β 4
 have h₂:=db3 hi α 2
 omega
include E in
theorem db6(hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)
  (hu:Raw.index H=6)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (h:bGQ.Net 132178 d a r p o f g w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν))
  (hc:w*132178≤c):
  (db5 H.totalDegree ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i):=by
 have hv:=db4 (Or.inl rfl) hν hw hu hf hm
 have hz (i:I):=extra hf (hv i)
 have ht:=bGQ.c2U E (aTl ρ) IRSProfile.card_index h hf hd hl hc hv
  (fun i=>(hz i).1) (fun i=>(hz i).2.1) (fun i=>(hz i).2.2.1) (fun i=>(hz i).2.2.2)
 simpa only[db5,norm,cfI.cfM,add_assoc,show(6+2)/3=2 by decide] using ht
def cfK(ρ:K →+* k)(fam:Family)(H:ahI k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},bGQ.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  bGQ.Line (aSW ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).cfM (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=u)(hu:5≤u)(hv:u≤7)
  (hm:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0∧(u+2)/3≤ν.degree∧ν.degree≤u ∧
   (∀x∈H.support,ord x=u→ν.degree≤c2Q.size (c2Q.pos x))∧cfK ρ fam H μ u ν:=by
 interval_cases u
 · obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=c7A.exists_minimal hh hy
   exact⟨ν,hν,hw,hf,hn,hn',hmin,fun h hd hl hc=>
    c7B.pay (E:=E) hν hw hf hy hn hn' hmin hm h hd hl hc⟩
 · obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=c7F.exists_minimal hh hy
   refine⟨ν,hν,hw,hf,hn,hn',hmin,?_⟩
   intro d a r p o f g w c h hd hl hc
   simp only[bar,show ¬(6:ℕ)=5 by decide,show ¬(6:ℕ)=7 by decide,if_false]
   split
   · exact db6 (E:=E) hν hw hf hy hm h hd hl hc
   exact c7F.c7O (E:=E) hν hw hf hy (by omega) hn' hmin hm h hd hl hc
 obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=c7E.exists_minimal hh hy
 exact⟨ν,hν,hw,hf,hn,hn',hmin,fun h hd hl hc=>
  c7E.c7O (E:=E) hν hw hf hy hn hn' hmin hm h hd hl hc⟩
end aaa.adI.cdo
end
end
section
noncomputable section
namespace aaa.adI.cdo
open MvPolynomial Finset abk.Geometry abk.agR aae abk.Protocol
open abk.a5m abk.a5m.Orbit Raw aeP aaq
open ProximityPrize.Benchmark bF1 bF4 abk.asb
open scoped Classical Pointwise
open ce2.ce0
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:ahI k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f g w c u:ℕ}
variable{i t:ℕ}
def ceY(b u q n i j:ℕ):Prop:=
 ∀L,i≤L→ L≤j →
  ∃(d a r p o f g w c i₀ i₁:ℕ) (x:ce1),bGQ.Net 132178 d a r p o f g w c ∧
  b≤d+n∧w*132178≤c∧(0+norm a r p o f g)*(262144-178276+132178)≤c ∧
  x.check b u (1000000000000*q+1) i₀ i₁ (bar b u n a r p o f g w c)=true ∧
  i₀≤L∧L≤ i₁
theorem leaf(h:bGQ.Net 132178 d a r p o f g w c)
  (hd:b≤d+n)(hw:w*132178≤c)
  (hc:(0+norm a r p o f g)*(262144-178276+132178)≤c)
  (x:ce1)(hx:x.check b u (1000000000000*q+1) i j (bar b u n a r p o f g w c)=true):
  ceY b u q n i j:=
 fun _ hi hj=>⟨d,a,r,p,o,f,g,w,c,i,j,x,h,hd,hw,hc,hx,hi,hj⟩
theorem connect(h:ceY b u q n i t)(h':ceY b u q n (t+1) j):
  ceY b u q n i j:=by
 intro L h₀ h₁
 by_cases ht:L≤t
 · exact h L h₀ ht
 exact h' L (by omega) h₁
theorem ce3(hlo:5≤u)(hhi:u≤7)
  (hp:Quote (118040^2) b u 335 145 (1000000000000*q+1))
  (h:∀n,(u+2)/3≤n→n≤u→ceY b u q n (132178*b) ((b+u)*178276+11*b)):
  ceZ b u q:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H T ha hf geo hH fit h₁ h₂
 subst b u
 by_contra! he
 apply(not_lt_of_ge (Nat.cast_le.mpr he:((1000000000000*q+1:ℕ):ℚ)≤T.card))
 by_cases ht:(H.totalDegree+Raw.index H)*178276≤altitude 132167 H
 · exact(bF4.aTt ha hf geo fit ht).trans_lt hp.basic
 have hl:=(lt_of_not_ge ht).le
 have hwide:=(bF4.ce7 H).trans (Nat.add_le_add_right hl _)
 choose μ hm using fun i=>aIG ha (aSW ρ i) (word ρ fam i)
 obtain⟨ν,_,_,_,hn,hn',_,hfull⟩:=basis (E:=E) ha.prime.ne_zero rfl hlo hhi hm
 obtain⟨d,a,r,p,o,f,g,w,c,i₀,i₁,x,hn₀,hd,hw,hc,hx,hi,hj⟩:=
  h _ hn hn' _ (aFu _ ha.prime.ne_zero) hwide
 have hl₁:=(bFY.ce4 ρ fit).ce5 (aTl ρ) IRSProfile.card_index
   (by have:=hn₀.constant;unfold norm;omega:0+norm a r p o f g≤w) hc (fiber H ν)
 exact ce6 ha hf geo hH fit hl hm hx hi hj (hfull hn₀ hd hl₁ hw)
end aaa.adI.cdo
end
end
end
