import ProximityPrize.SubmissionLower.FixedPriorUnion19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.adI.nwc
open MvPolynomial Finset Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P Z₀:Polynomial k}{d g n m a w r:ℕ}{F:ahI k}
local notation "T" => Polynomial.X (R:=k)
local notation "c" => Polynomial.C (R:=k)
def drop(d:ℕ)(P:Polynomial k):=T*Polynomial.derivative P-c (d:k)*P
theorem nw6(hp:P.natDegree≤d):(drop d P).natDegree≤d-1:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 obtain⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
 rw[drop,Polynomial.coeff_sub,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,
   Polynomial.coeff_C_mul]
 by_cases he:i+1=d
 · subst d
   push_cast
   ring
 have hh:P.natDegree< i+1:=by omega
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt hh]
 ring
def desc(d:ℕ)(P:Polynomial k):Coord→ Polynomial k:=
 ![P,drop d P,drop (d-1) (drop d P),drop (d-2) (drop (d-1) (drop d P))]
theorem nw5(hp:P.natDegree≤d)(i:Coord):
  (desc d P i).natDegree≤d-i.val:=by
 have h:=nw6 hp
 have h2:(drop (d-1) (drop d P)).natDegree≤d-2:=by
  exact nw6 h
 fin_cases i
 · exact hp
 · exact h
 · exact h2
 · exact nw6 h2
def aI5{R:Type} [CommRing R](D:R)(v:Coord→R):Coord→R:=
 ![v 0,v 1-D*v 0,v 2+(2-2*D)*v 1+D*(D-1)*v 0,
  v 3+(6-3*D)*v 2+3*(D-1)*(D-2)*v 1-D*(D-1)*(D-2)*v 0]
def ascend(d:ℕ)(i:Coord):ahI k:=
 aI5 (cc (c (d:k))) (fun j=>cc (T^j.val)*xx j) i
theorem nw4(hp:3≤d)(P:Polynomial k)(i:Coord):
  aI5 (c (d:k)) (fun j=>T^j.val*state P j) i=desc d P i:=by
 fin_cases i<;>simp[aI5,desc,drop,state,Polynomial.derivative_mul,
  Nat.cast_sub (show 1≤d by omega),Nat.cast_sub (show 2≤d by omega),map_ofNat]<;>ring
def back{R:Type} [CommRing R](D:R)(v:Coord→R):Coord→R:=
 ![v 0,v 1+D*v 0,v 2+(2*D-2)*v 1+D*(D-1)*v 0,
  v 3+(3*D-6)*v 2+3*(D-1)*(D-2)*v 1+D*(D-1)*(D-2)*v 0]
theorem nw9{R:Type} [CommRing R](D:R)(v:Coord→R):
  aI5 D (back D v)=v:=by
 ext i
 fin_cases i<;>simp[back,aI5]<;>ring
theorem nxa{R:Type} [CommRing R](D:R)(v u:Coord→R):
  aI5 D (fun i=>v i+u i)=(fun i=>aI5 D v i+aI5 D u i):=by
 ext i
 fin_cases i<;>simp[aI5]<;>ring
theorem nxc{R:Type} [CommRing R](D z:R)(v:Coord→R):
  aI5 D (fun i=>z*v i)=(fun i=>z*aI5 D v i):=by
 ext i
 fin_cases i<;>simp[aI5]<;>ring
theorem nxb{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (D:R)(v:Coord→R)(i:Coord):
  φ (aI5 D v i)=aI5 (φ D) (fun j=>φ (v j)) i:=by
 fin_cases i<;>simp[aI5,map_ofNat]
def nwf(d:ℕ):ahI k →ₐ[Polynomial k] ahI k:=aeval (ascend d)
def nxd(d:ℕ)(i:Coord):ahI k:=
 cc (T^(3-i.val))*back (cc (c (d:k))) xx i
theorem arh(D:ℕ)(v:Coord→ahI k)(i:Coord):
  aeval v (ascend D i:ahI k)=aI5 (cc (c (D:k))) (fun j=>cc (T^j.val)*v j) i:=by
 fin_cases i<;>simp[ascend,aI5,algebraMap_eq,map_ofNat]
theorem exchange(d:ℕ)(i:Coord):
  aeval (nxd d) (ascend d i:ahI k)=cc (T^3)*xx i:=by
 rw[arh]
 have he (j:Coord):cc (T^j.val)*nxd d j=cc (T^3)*back (cc (c (d:k))) xx j:=by
  rw[nxd,←mul_assoc,←map_mul,←pow_add,show j.val+(3-j.val)=3 by omega]
 simp_rw [he]
 rw[nxc,nw9]
theorem expand(v:Coord→ahI k)(d:ℕ)(G:ahI k):
  aeval v (nwf d G)=aeval (fun i=>aeval v (ascend d i:ahI k)) G:=by
 have h:(aeval (R:=Polynomial k) v).comp (nwf d)=aeval (fun i=>aeval v (ascend d i:ahI k)):=by
  ext i
  simp[nwf]
 exact DFunLike.congr_fun h G
def nw1(f:Coord→ℕ):ahI k →ₐ[Polynomial k] ahI k:=
 aeval (fun j=>cc (T^(f j))*xx j)
def delta(f:Coord→ℕ)(x:Shape):=f 0*x 0+f 1*x 1+f 2*x 2+f 3*x 3
theorem nw3(f:Coord→ℕ)(x:Shape)(p:Polynomial k):
  nw1 f (monomial x p)=monomial x (T^(delta f x)*p):=by
 rw[aGq,aGq]
 simp only[nw1,delta,pow_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq,mul_pow,pow_mul]
 ring
theorem nw2(f:Coord→ℕ)(F:ahI k)(x:Shape):
  (nw1 f F).coeff x=T^(delta f x)*F.coeff x:=by
 conv_lhs=>rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [nw3,coeff_monomial]
 by_cases hx:x∈F.support
 · simp[hx]
 · simp[hx,notMem_support_iff.mp hx]
theorem nwg(d:ℕ):Function.Injective (nwf (k:=k) d):=by
 intro F G he
 have h:=congrArg (aeval (R:=Polynomial k) (nxd (k:=k) d)) he
 rw[expand,expand] at h
 simp_rw [exchange] at h
 change nw1 (fun _=>3) F=nw1 (fun _=>3) G at h
 ext x:1
 have a:=congrArg (fun P:ahI k=>P.coeff x) h
 rw[nw2,nw2] at a
 exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) a
def aNz(d:ℕ):ahI k →ₐ[Polynomial k] ahI k:=
 aeval (aI5 (cc (c (d:k))) xx)
theorem nw8(d:ℕ)(F:ahI k):nwf d F=nw1 Fin.val (aNz d F):=by
 have h:nwf (k:=k) d=(nw1 Fin.val).comp (aNz d):=by
  ext i
  fin_cases i<;>simp[nwf,nw1,ascend,aNz,aI5,algebraMap_eq,map_ofNat]
 rw[h]
 rfl
theorem nw7(d:ℕ)(F:ahI k)(x:Shape):
  (nwf d F).coeff x=T^(ord x)*(aNz d F).coeff x:=by
 rw[nw8,nw2]
 congr 2
 simp[delta,ad8]
end aaa.adI.nwc
end
end
section
noncomputable section
namespace aaa.adI.nwc
open MvPolynomial Finset Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P Z₀:Polynomial k}{d g n m a w r:ℕ}{F:ahI k}
local notation "T" => Polynomial.X (R:=k)
local notation "c" => Polynomial.C (R:=k)
variable{G:ahI k}{h:ℕ}
theorem diff(hF:aJd g h F)(hG:aJd g h G):
  aJd g h (F-G):=by
 intro x
 rw[MvPolynomial.coeff_sub]
 exact(Polynomial.natDegree_sub_le ..).trans (max_le (hF x) (hG x))
theorem nxW{v:Coord→ahI k}(hv:∀i,aJd g h (v i))
  (D:k)(i:Coord):aJd g h (aI5 (cc (c D)) v i):=by
 have hd:aJd g 0 (cc (c D)):=aJd.const (by simp) _
 have hn (n:ℕ):aJd g 0 (n:ahI k):=aJd.num g n
 have ht (m n:ℕ):aJd g 0 ((m:ahI k)-(n:ahI k)*cc (c D)):=
  diff (hn m) ((hn n).mul hd)
 have hu (n:ℕ):=diff hd (hn n)
 fin_cases i<;>simp[aI5]
 · exact hv 0
 · exact diff (hv 1) (by simpa using hd.mul (hv 0))
 · refine aJd.add (aJd.add (hv 2) ?_) ?_
   · simpa using (ht 2 2).mul (hv 1)
   · simpa using (hd.mul (hu 1)).mul (hv 0)
 · refine diff (aJd.add (aJd.add (hv 3) ?_) ?_) ?_
   · simpa using (ht 6 3).mul (hv 2)
   · simpa using (((hn 3).mul (hu 1)).mul (hu 2)).mul (hv 1)
   · simpa using ((hd.mul (hu 1)).mul (hu 2)).mul (hv 0)
theorem nyJ(hd:6≤d)(hz:Z₀.natDegree≤d+g)(i j:Coord):
  aJd (g+6) (d-i.val) (cc (T^j.val)*arc (fun u=>cc (state Z₀ u)) xx j):=by
 have ha:Z₀.natDegree≤d-6+(g+6):=by omega
 have hl (i j:Coord):=aJd.coord (aKb ha j) i
 have ht:aJd (g+6) (d-6) (arc (fun u=>cc (state Z₀ u)) xx j):=by
  rw[aJf]
  fin_cases j
  · exact hl 0 0
  · exact(hl 0 1).add (hl 1 0)
  · simp only[mul_assoc]
    exact_mod_cast ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
  · simp only[mul_assoc]
    exact_mod_cast (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)
 have he:(T^j.val).natDegree≤j.val:=by simp
 exact((aJd.const he _).mul ht).mono (by omega)
theorem nyK(hd:6≤d)(hp:P.natDegree≤d)
  (hz:Z₀.natDegree≤d+g)(i:Coord):
  aJd (g+6) (d-i.val) (aeval (aJH P Z₀) (ascend d i:ahI k)):=by
 rw[arh]
 simp only[aJH,Pi.add_apply,mul_add,←map_mul,nxa]
 apply aJd.add
 · rw[←nxb,nw4 (by omega)]
   exact aJd.const (nw5 hp i) _
 · exact nxW (nyJ hd hz i) _ _
variable{S:Finset Shape}{z:ℕ}
def width(d z h:ℕ)(x:Shape):=h+z+ord x-d*x.degree
theorem nyL(hd:6≤d)(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (hf:F∈aG5 k S (width d z h)):
  aJd (g+6) (h+z-1) (aeval (aJH P Z₀) (nwf d F)):=by
 have ht:=nyK hd hp hz
 rw[expand,F.as_sum,map_sum]
 refine aJd.sum fun x hx=> ?_
 obtain⟨_,he⟩:=aG7.mp hf x hx
 rw[width,ad8,adW,mul_add,mul_add,mul_add] at he
 rw[aGq]
 simp only[map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
 refine(((((aJd.const (P:=F.coeff x) le_rfl (g+6)).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono ?_
 change _+(d-0)*x 0+(d-1)*x 1+(d-2)*x 2+(d-3)*x 3≤_
 rw[Nat.sub_zero,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul]
 have h1:=Nat.mul_le_mul_right (x 1) (show 1≤d by omega)
 have h2:=Nat.mul_le_mul_right (x 2) (show 2≤d by omega)
 have h3:=Nat.mul_le_mul_right (x 3) (show 3≤d by omega)
 simp only[one_mul] at *
 omega
theorem extract(hx:aJd g (h+z-1) (cc (T^z)*F)):
  aJd g (h-1) F:=by
 intro x
 have hb:=hx x
 by_cases he:F.coeff x=0
 · simp[he]
 rw[MvPolynomial.coeff_C_mul,Polynomial.natDegree_mul
  (pow_ne_zero _ Polynomial.X_ne_zero) he,Polynomial.natDegree_X_pow] at hb
 omega
theorem nyI(hd:6≤d)(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (hf:F∈aG5 k S (width d z h))(he:nwf d F=cc (T^z)*G):
  aJd (g+6) (h-1) (aeval (aJH P Z₀) G):=by
 have hb:=nyL hd hp hz hf
 rw[he,map_mul,aeval_C,algebraMap_eq] at hb
 exact extract hb
end aaa.adI.nwc
end
end
section
noncomputable section
namespace aaa.adI.nwc
open MvPolynomial Finset Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P Z₀:Polynomial k}{d g n m a w r:ℕ}{F:ahI k}
local notation "T" => Polynomial.X (R:=k)
local notation "c" => Polynomial.C (R:=k)
open abk.Geometry
variable{x y:Shape}{S:Finset Shape}{h z:ℕ}{G:ahI k}
def aOK(S:Finset Shape):=
 ∀x∈S, ∀y:Shape,(∀f:Coord→ℕ,Monotone f →
  Finsupp.weight f y≤Finsupp.weight f x)→y∈S
theorem nxV{f:Coord→ℕ}(hm:Monotone f)(D:Polynomial k)(i:Coord):
  abo f (f i) (aI5 (cc D) xx i):=by
 have hv (j:Coord) (hj:j≤ i):abo f (f i) (xx j):=
  (abo.var j).mono (hm hj)
 have hn (n:ℕ):abo f 0 (n:ahI k):=by
  simpa only[map_natCast] using abo.const (w:=f) (σ:=Coord) (n:Polynomial k)
 have hd:abo f 0 (cc D):=abo.const _
 have ht (m n:ℕ):abo f 0 ((m:ahI k)-(n:ahI k)*cc D):=
  (hn m).sub ((hn n).mul hd)
 have hu (n:ℕ):=hd.sub (hn n)
 fin_cases i<;>simp[aI5]
 · exact hv 0 le_rfl
 · exact(hv 1 le_rfl).sub ((hv 0 (by decide)).alo D)
 · refine abo.add (abo.add (hv 2 le_rfl) ?_) ?_
   · simpa using (ht 2 2).mul (hv 1 (by decide))
   · simpa using (hd.mul (hu 1)).mul (hv 0 (by decide))
 · refine abo.sub (abo.add (abo.add (hv 3 le_rfl) ?_) ?_) ?_
   · simpa using (ht 6 3).mul (hv 2 (by decide))
   · simpa using (((hn 3).mul (hu 1)).mul (hu 2)).mul (hv 1 (by decide))
   · simpa using ((hd.mul (hu 1)).mul (hu 2)).mul (hv 0 (by decide))
theorem nxX(d:ℕ)(x:Shape)(p:Polynomial k)
  {f:Coord→ℕ}(hm:Monotone f):
  abo f (Finsupp.weight f x) (aNz d (monomial x p)):=by
 have hh (i:Coord):abo f (f i) (aNz d (xx i)):=by
  rw[aNz,aeval_X]
  exact nxV hm _ _
 have hc:abo f 0 (aNz d (cc p)):=by
  rw[algHom_C]
  exact abo.const _
 have ht:=abo.term (a:=x) (aNz (k:=k) d).toRingHom hc hh
 rw[zero_add] at ht
 exact ht
theorem nxZ(d:ℕ)(hs:aOK S)(hf:F.support⊆S):
  (aNz d F).support⊆S:=by
 intro y hy
 rw[F.as_sum,map_sum] at hy
 obtain⟨x,hx,h⟩:=mem_biUnion.mp (support_sum hy)
 exact hs _ (hf hx) _ (fun f hm=>nxX d x _ hm y h)
theorem nxU(d:ℕ)(F:ahI k):
  (nwf d F).support=(aNz d F).support:=by
 ext x
 rw[MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,nw7]
 simp[pow_ne_zero _ Polynomial.X_ne_zero]
theorem nxT(hs:aOK S)(hf:F∈aG5 k S (width d z h))
  (he:nwf d F=cc (T^z)*G):G.support⊆S:=by
 have ht:(nwf d F).support⊆S:=by
  rw[nxU]
  exact nxZ d hs (fun x hx=>(aG7.mp hf x hx).1)
 rw[he] at ht
 intro x hx
 exact ht (MvPolynomial.mem_support_iff.mpr (by
  rw[MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (MvPolynomial.mem_support_iff.mp hx)))
theorem aNB(d:ℕ)(hf:aJd 0 h F):aJd 0 h (aNz d F):=by
 have hv (i:Coord):aJd 0 0 (xx i):=by
  simpa only[map_one,mul_one] using
   aJd.coord (g:=0) (h:=0) (P:=(1:Polynomial k)) (by simp) i
 have ht (i:Coord):aJd 0 0 ((aNz d) (xx i)):=by
  rw[aNz,aeval_X]
  exact nxW hv _ _
 rw[F.as_sum,map_sum]
 refine aJd.sum fun x _=> ?_
 have hu:(F.coeff x).natDegree≤h:=by simpa using hf x
 rw[aGq]
 simp only[map_mul,map_pow,algHom_C]
 refine(((((aJd.const hu 0).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono (by simp)
theorem nxY(hd:∀x∈S,ord x≤z)
  (hf:F∈aG5 k S (width d z h))
  (hy:y∈(aNz d F).support):
  ((aNz d F).coeff y).natDegree+d*y.degree<h+2*z:=by
 have hb (x:Shape) (hx:x∈F.support):(F.coeff x).natDegree+d*x.degree<h+2*z:=by
  obtain⟨he,hr⟩:=aG7.mp hf x hx
  have hw:=hd x he
  rw[width] at hr
  omega
 have ht (x:Shape) (hy:y∈(aNz d (monomial x (F.coeff x))).support):
   y.degree≤x.degree:=by
  rw[Finsupp.degree_eq_weight_one]
  exact nxX (f:=fun _=>1) d x _ (fun _ _ _=>le_rfl) _ hy
 have hh:d*y.degree<h+2*z:=by
  rw[F.as_sum,map_sum] at hy
  obtain⟨x,hx,h⟩:=mem_biUnion.mp (support_sum hy)
  have hc:=Nat.mul_le_mul_left d (ht x h)
  have ha:=hb x hx
  omega
 suffices ((aNz d F).coeff y).natDegree≤h+2*z-1-d*y.degree by omega
 rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro x hx
 by_cases he:y∈(aNz d (monomial x (F.coeff x))).support
 · have hc:=Nat.mul_le_mul_left d (ht x he)
   have hv:aJd 0 (F.coeff x).natDegree (monomial x (F.coeff x)):=by
    intro u
    rw[coeff_monomial]
    split<;>simp
   have hn:=aNB d hv y
   have ha:=hb x hx
   simp only[zero_mul,add_zero] at hn
   omega
 rw[notMem_support_iff.mp he,Polynomial.natDegree_zero]
 exact Nat.zero_le _
theorem nxS(hs:aOK S)(hd:∀x∈S,ord x≤z)
  (hf:F∈aG5 k S (width d z h))(he:nwf d F=cc (T^z)*G)
  (hy:y∈G.support):(G.coeff y).natDegree+d*y.degree<h+2*z:=by
 have ho:=hd y (nxT hs hf he hy)
 have hp:y∈(aNz d F).support:=by
  rw[←nxU,he,MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (MvPolynomial.mem_support_iff.mp hy)
 have ht:=nxY hd hf hp
 have hc:=nw7 d F y
 rw[he,MvPolynomial.coeff_C_mul] at hc
 have he':=congrArg Polynomial.natDegree hc
 rw[Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
   (MvPolynomial.mem_support_iff.mp hy),
  Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
   (MvPolynomial.mem_support_iff.mp hp),Polynomial.natDegree_X_pow,Polynomial.natDegree_X_pow] at he'
 omega
theorem nx0(hd:2*z≤d)(hb:∀x∈S,ord x≤z)
  (hf:F∈aG5 k S (width d z 0))(he:nwf d F=cc (T^z)*G):
  F=0:=by
 have hz (x:Shape) (hx:x∈F.support):x=0:=by
  obtain⟨hs,hh⟩:=aG7.mp hf x hx
  have ht:=hb x hs
  rw[width] at hh
  have hx0:x.degree=0:=by
   by_contra ht'
   have:=Nat.mul_le_mul_left d (show 1≤x.degree by omega)
   rw[mul_one] at this
   omega
  rw[adW] at hx0
  ext i
  fin_cases i<;>simp<;>omega
 have h0:nwf d F=F:=by
  conv_lhs=>rw[F.as_sum,map_sum]
  conv_rhs=>rw[F.as_sum]
  apply sum_congr rfl
  intro x hx
  rw[hz x hx,←C_apply,algHom_C]
  rfl
 rw[h0] at he
 by_contra hne
 obtain⟨x,hx⟩:=support_nonempty.mpr hne
 have hh:=(aG7.mp hf x hx).2
 have hq:cc (T^z)∣F:=⟨G,he⟩
 rw[C_dvd_iff_dvd_coeff] at hq
 have hy:=Polynomial.natDegree_le_of_dvd (hq x)
  (MvPolynomial.mem_support_iff.mp hx)
 rw[Polynomial.natDegree_X_pow] at hy
 rw[width,hz x hx,show ord 0=0 by simp[ord]] at hh
 rw[hz x hx] at hy
 omega
end aaa.adI.nwc
end
end
section
noncomputable section
namespace aaa.adI.nwc
open MvPolynomial Finset Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P Z₀:Polynomial k}{d g n m a w r:ℕ}{F:ahI k}
local notation "T" => Polynomial.X (R:=k)
local notation "c" => Polynomial.C (R:=k)
variable{G:ahI k}{h z:ℕ}{S:Finset Shape}{U:Submodule k (ahI k)}
def raw(k:Type)[Field k](d:ℕ):ahI k →ₗ[k] ahI k:=
 (nwf d).toLinearMap.restrictScalars k
def times(k:Type)[Field k](z:ℕ):ahI k →ₗ[k] ahI k:=
 LinearMap.mul k _ (MvPolynomial.C (Polynomial.X^z))
theorem nyt(k:Type)[Field k](z:ℕ):Function.Injective (times k z):=
 fun _ _ he=>mul_left_cancel₀
  (show(MvPolynomial.C (Polynomial.X^z):ahI k)≠0 by rw[Ne,MvPolynomial.C_eq_zero];exact pow_ne_zero z Polynomial.X_ne_zero) he
def source(S:Finset Shape)(d z h:ℕ)(U:Submodule k (ahI k)):Submodule k (ahI k):=
 aG5 k S (width d z h)⊓(U.map (times k z)).comap (raw k d)
def frame(k:Type)[Field k](S:Finset Shape)(d z h:ℕ):Submodule k (ahI k):=
 ((aG5 k S (width d z h)).map (raw k d)).comap (times k z)
theorem mem_source:F∈source S d z h U↔
  F∈aG5 k S (width d z h)∧ ∃G∈U,nwf d F=cc (T^z)*G:=by
 rw[source,Submodule.mem_inf,Submodule.mem_comap,Submodule.mem_map]
 exact and_congr_right' (exists_congr fun G=>and_congr_right' eq_comm)
theorem azZ:G∈frame k S d z h↔
  ∃F∈aG5 k S (width d z h),nwf d F=cc (T^z)*G:=Iff.rfl
instance source_fin:Module.Finite k (source S d z h U):=
 Submodule.finiteDimensional_of_le (inf_le_left:source S d z h U ≤
  aG5 k S (width d z h))
theorem correspondence(S:Finset Shape)(d z h:ℕ)(U:Submodule k (ahI k)):
  (source S d z h U).map (raw k d)=(frame k S d z h⊓U).map (times k z):=by
 ext R
 constructor
 · rintro ⟨F,hF,rfl⟩
   obtain⟨hf,G,hG,he⟩:=mem_source.mp hF
   exact⟨G,⟨azZ.mpr ⟨F,hf,he⟩,hG⟩,he.symm⟩
 rintro ⟨G,⟨hG,hU⟩,rfl⟩
 obtain⟨F,hf,he⟩:=azZ.mp hG
 exact⟨F,mem_source.mpr ⟨hf,G,hU,he⟩,he⟩
theorem dimension(S:Finset Shape)(d z h:ℕ)(U:Submodule k (ahI k)):
  finrank k (source S d z h U)=finrank k ↥(frame k S d z h⊓U:Submodule k (ahI k)):=by
 rw[(Submodule.equivMapOfInjective (raw k d) (nwg d) _).finrank_eq,
  correspondence,←(Submodule.equivMapOfInjective (times k z) (nyt k z) _).finrank_eq]
instance frame_fin:Module.Finite k (frame k S d z h):=by
 have he:Module.Finite k ((frame k S d z h).map (times k z)):=by
  have ht:=correspondence S d z h (⊤ : Submodule k (ahI k))
  rw[_root_.inf_top_eq] at ht
  rw[←ht]
  infer_instance
 exact Module.Finite.equiv (Submodule.equivMapOfInjective _ (nyt k z) _).symm
def aCQ(k:Type)[Field k](S:Finset Shape)(d z:ℕ):
  ahI k →ₗ[k] ((x:S)→Fin (z-ord x.val)→k) where
 toFun F x i:=((aNz d F).coeff x.val).coeff i.val
 map_add' F G:=by
  ext x i
  simp only[map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
 map_smul' β F:=by
  ext x i
  rw[aGd,map_mul,algHom_C,algebraMap_eq,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,
   Pi.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
theorem nyq(hs:aOK S)(hf:F∈aG5 k S (width d z h))
  (he:aCQ k S d z F=0):
  F∈source S d z h ⊤ := by
 have hh:cc (T^z)∣nwf d F:=by
  rw[C_dvd_iff_dvd_coeff]
  intro x
  rw[nw7]
  by_cases hx:x∈(aNz d F).support
  · have hm:x∈S:=nxZ d hs (fun y hy=>(aG7.mp hf y hy).1) hx
    have hv:T^(z-ord x)∣(aNz d F).coeff x:=by
     refine Polynomial.X_pow_dvd_iff.mpr fun i hi=> ?_
     exact congrFun (congrFun he ⟨x,hm⟩) ⟨i,hi⟩
    exact(pow_dvd_pow T (show z≤ord x+(z-ord x) by omega)).trans
     (by rw[pow_add];exact mul_dvd_mul (dvd_refl _) hv)
  rw[notMem_support_iff.mp hx,mul_zero]
  exact dvd_zero _
 obtain⟨G,hG⟩:=hh
 exact mem_source.mpr ⟨hf,G,Submodule.mem_top,hG⟩
def fee(S:Finset Shape)(z:ℕ):= ∑x∈S,(z-ord x)
def agE(S:Finset Shape)(d z h:ℕ):= ∑x∈S,width d z h x
theorem nys(k:Type)[Field k](hs:aOK S)(d z h:ℕ):
  agE S d z h≤fee S z+finrank k (frame k S d z h):=by
 have hh:=aFO (V:=aG5 k S (width d z h)) (W:=source S d z h ⊤)
  (aCQ k S d z) (fun _ hf he=>nyq hs hf he)
 rw[dimension,_root_.inf_top_eq,aG6] at hh
 refine hh.trans (Nat.add_le_add_right ?_ _)
 refine(Submodule.finrank_le _).trans_eq ?_
 rw[Module.finrank_pi_fintype]
 simp only[Module.finrank_pi,Fintype.card_fin]
 exact Finset.sum_attach S (fun x=>z-ord x)
variable{ι:Type}{pin msg:ι→k}
def permits(pin msg:ι→k)(m:ℕ):Submodule k (ahI k):=
 LinearMap.ker (LinearMap.pi fun i=>aFD (pin i) (msg i) m)
theorem nyr:F∈permits pin msg m↔accepts pin msg m F:=by
 rw[permits,LinearMap.mem_ker]
 exact⟨fun he i=>aFE.mp (LinearMap.mem_ker.mpr (congrFun he i)),
  fun hx=>funext fun i=>LinearMap.mem_ker.mp (aFE.mpr (hx i))⟩
theorem nmm[Fintype ι](pin msg:ι→k){B:ℕ}(hs:aOK S)(d z h m:ℕ)
  (cost:∀α β:k, ∀V:Submodule k (ahI k),(∀F∈V,F.support⊆S) →
   finrank k (V.map (aFD α β m))≤B):
  agE S d z h≤fee S z+(Fintype.card ι*B +
   finrank k (source S d z h (permits pin msg m))):=by
 rw[dimension]
 let V:=frame k S d z h
 have hv:∀F∈V,F.support⊆S:=by
  intro F hF
  obtain⟨G,hg,he⟩:=azZ.mp hF
  exact nxT hs hg he
 haveI:Module.Finite k ↥(V⊓permits pin msg m:Submodule k (ahI k)):=
  Submodule.finiteDimensional_of_le (inf_le_left:V⊓permits pin msg m≤V)
 refine(nys k hs d z h).trans (Nat.add_le_add_left ?_ _)
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=V) (W:=V⊓permits pin msg m)
  (fun i=>aFD (pin i) (msg i) m) (fun _ hf he=>⟨hf,nyr.mpr
   (fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i)))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>cost _ _ V hv
end aaa.adI.nwc
end
end
section
noncomputable section
namespace aaa.adI.nwc
open MvPolynomial Finset Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P Z₀:Polynomial k}{d g n m a w r:ℕ}{F:ahI k}
local notation "T" => Polynomial.X (R:=k)
open abk.Geometry abk.agR abk.asb
open aeP Raw aae
variable{G:ahI k}{h z j t:ℕ}{S:Finset Shape}{U:Submodule k (ahI k)}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def edge(k:Type)[Field k](d z n:ℕ):ahI k →ₗ[k] (Shape→k) where
 toFun R x:=(R.coeff x).coeff (width d z n x)
 map_add' R S:=by
  ext x
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
 map_smul' c R:=by
  ext x
  rw[aGd,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Pi.smul_apply,
   RingHom.id_apply,smul_eq_mul]
theorem nwh(hf:F∈aG5 k S (width d z (n+1)))(x:Shape):
  (F.coeff x).natDegree≤width d z n x:=by
 by_cases hx:x∈F.support
 · have hh:=(aG7.mp hf x hx).2
   unfold width at *
   omega
 rw[notMem_support_iff.mp hx,Polynomial.natDegree_zero]
 exact Nat.zero_le _
theorem nwd(hf:F∈source S d z (n+1) U)(he:edge k d z n F=0):
  F∈source S d z n U:=by
 obtain⟨hp,ha⟩:=mem_source.mp hf
 refine mem_source.mpr ⟨aG7.mpr fun x hx=> ?_,ha⟩
 obtain⟨hs,hh⟩:=aG7.mp hp x hx
 refine⟨hs,?_⟩
 by_contra he'
 have h₀:(F.coeff x).coeff (width d z n x)=0:=congrFun he x
 have hq:=nwh hp x
 rw[show width d z n x=(F.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
 exact Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hx) h₀
theorem nwe(S:Finset Shape)(d z n:ℕ)(U:Submodule k (ahI k)):
  finrank k (source S d z (n+1) U) ≤
   finrank k ((source S d z (n+1) U).map (edge k d z n))+finrank k (source S d z n U):=
 aFO _ fun _ hf he=>nwd hf he
variable{ι:Type} [Fintype ι]{W W':ι→ahI k}
theorem relation(hf:∀i,W i∈aG5 k S (width d z (n+1)))
  (hi:LinearIndependent k (fun i=>edge k d z n (W i)))
  (p:ι→ Polynomial k)(hh: ∑i,cc (p i)*W i=0)(i:ι):p i=0:=by
 by_contra he
 let I:=Finset.univ.filter (fun j=>p j≠0)
 obtain⟨j,hj,hmax⟩:=Finset.exists_max_image I (fun j=>(p j).natDegree)
  ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
 have hj':=(mem_filter.mp hj).2
 have hle (i:ι):(p i).natDegree≤(p j).natDegree:=by
  by_cases h:p i=0
  · rw[h,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
 apply Polynomial.leadingCoeff_ne_zero.mpr hj'
 rw[←Polynomial.coeff_natDegree]
 refine Fintype.linearIndependent_iff.mp hi (fun i=>(p i).coeff (p j).natDegree) ?_ j
 ext x:1
 have hh':=congrArg (fun P:ahI k=>
  (P.coeff x).coeff ((p j).natDegree+width d z n x)) hh
 simp only[MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Polynomial.finsetSum_coeff,
  MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hh'
 rw[Finset.sum_apply]
 refine Eq.trans (sum_congr rfl fun i _=> ?_) hh'
 rw[Polynomial.coeff_mul_add_eq_of_natDegree_le (hle i) (nwh (hf i) x)]
 rfl
theorem independent(hf:∀i,W i∈aG5 k S (width d z (n+1)))
  (he:∀i,nwf d (W i)=cc (T^z)*W' i)
  (hi:LinearIndependent k (fun i=>edge k d z n (W i))):
  LinearIndependent E (fun i=>toE (W' i)):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 obtain⟨q,hq,p,hp⟩:=atR (E:=k) c
 have hh: ∑j,cc (p j)*W' j=0:=by
  apply aEo (E:=E)
  rw[map_sum,map_zero]
  have hq':=congrArg (fun F:MvPolynomial Coord E=>ν q•F) hc
  rw[smul_zero,Finset.smul_sum] at hq'
  refine Eq.trans (sum_congr rfl fun j _=> ?_) hq'
  rw[map_mul,map_C,hp,smul_smul,Algebra.smul_def,algebraMap_eq]
 have ht: ∑j,cc (p j)*W j=0:=by
  apply nwg d
  rw[map_sum,map_zero]
  simp only[map_mul,he,algHom_C,algebraMap_eq]
  rw[show ∑j,cc (p j)*(cc (T^z)*W' j)=cc (T^z)*∑j,cc (p j)*W' j by
   rw[Finset.mul_sum];exact sum_congr rfl fun j _=>mul_left_comm ..,hh,mul_zero]
 have h₀:=relation hf hi p ht i
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[h₀,map_zero]))).resolve_left hq
def axa(E:Type)[Field E][Algebra (Polynomial k) E]
  (S:Finset Shape)(d z h:ℕ)(U:Submodule k (ahI k)):=
 Submodule.span E ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) ''
  ((frame k S d z h⊓U:Submodule k (ahI k)):Set (ahI k)))
theorem step(hn:n<t)(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E](U:Submodule k (ahI k))
  [Module.Finite E (axa E S d z t U)]:
  finrank k (source S d z (n+1) U) ≤
   finrank E (axa E S d z t U)+finrank k (source S d z n U):=by
 refine(nwe ..).trans (Nat.add_le_add_right ?_ _)
 let V:=source S d z (n+1) U
 let B:=V.map (edge k d z n)
 let b:=Module.finBasis k B
 have hm (i:Fin (finrank k B)):
   ∃p∈V,edge k d z n p=(b i).val:=(b i).property
 choose p hp he using hm
 have hi:LinearIndependent k (fun i=>edge k d z n (p i)):=by
  simp_rw [he]
  exact b.linearIndependent.map' B.subtype (LinearMap.ker_eq_bot.mpr B.subtype_injective)
 choose f hf hq using fun i=>(mem_source.mp (hp i)).2
 have hj:=independent (E:=E) (fun i=>(mem_source.mp (hp i)).1) hq hi
 have hs:Submodule.span E (Set.range fun i=>
   MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) (f i))≤axa E S d z t U:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Submodule.subset_span ⟨f i,⟨azZ.mpr ⟨p i,?_,hq i⟩,hf i⟩,rfl⟩
  refine aG7.mpr fun x hx=> ?_
  obtain⟨hx',hh⟩:=aG7.mp (mem_source.mp (hp i)).1 x hx
  refine⟨hx',?_⟩
  unfold width at *
  omega
 have h':=Submodule.finrank_mono hs
 rw[finrank_span_eq_card hj,Fintype.card_fin] at h'
 exact h'
end aaa.adI.nwc
end
end
section
noncomputable section
namespace aaa.adI.nwc
open MvPolynomial Finset Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P Z₀:Polynomial k}{d g n m a w r:ℕ}{F:ahI k}
open abk.Geometry abk.agR abk.asb
open aeP Raw aae
variable{G:ahI k}{h z j t:ℕ}{S:Finset Shape}{U:Submodule k (ahI k)}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
structure Limits(S:Finset Shape) (a w d:ℕ):Prop where
 lower:aOK S
 bound:∀x∈S,x.degree≤a∧ord x≤w
 gap:2*w≤d
 six:6≤d
theorem Limits.ord_le(hS:Limits S a w d)(x:Shape)(hx:x∈S):ord x≤w:=
 (hS.bound x hx).2
theorem empty(hS:Limits S a w d)(U:Submodule k (ahI k)):source S d w 0 U= ⊥ := by
 apply eq_bot_iff.mpr
 intro F hf
 obtain⟨hp,G,_,he⟩:=mem_source.mp hf
 exact(Submodule.mem_bot _).mpr (nx0 hS.gap hS.ord_le hp he)
theorem nyf(hS:Limits S a w d)(hf:F∈frame k S d w h):
  toE F∈flat.frame E a w:=by
 rw[aCi,ajn,ajo]
 apply aF7.mp
 obtain⟨G,hg,he⟩:=azZ.mp hf
 apply mem_box.mpr
 intro x hx
 obtain⟨hd,hw⟩:=hS.bound x (nxT hS.lower hg he hx)
 exact entry.mpr ⟨hd,hw,by rw[ad8] at hw;omega⟩
theorem nyH(hS:Limits S a w d):
  axa E S d w h U≤flat.frame E a w:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨F,⟨hF,_⟩,rfl⟩
 exact nyf hS hF
variable{ι J:Type}{pin msg:ι→k}{aaR:Finset J}{jets:J→ Coord→E}
def Aligned(pin msg:ι→k)(aaR:Finset J)(jets:J→ Coord→E)(d g:ℕ):=
 Function.Injective pin∧ ∀t∈aaR, ∃(P:Polynomial k) (s:Finset ι),
  jets t=point E P∧P.natDegree≤d∧s.card=d+g∧ ∀i∈s,P.eval (pin i)=msg i
def budget(m d g j:ℕ):=m*(d+g)-(g+6)*j
variable[CharP k 2130706433]
theorem nye(hS:Limits S a w d){s:Finset ι}
  (hi:Function.Injective pin)(hp:P.natDegree≤d)(hz:s.card=d+g)
  (akt:∀i∈s,P.eval (pin i)=msg i)
  (hf:F∈frame k S d w (budget m d g j))(ha:F∈permits pin msg m):
  toE F∈afE (point E P) (j+1):=by
 obtain⟨G,hg,he⟩:=azZ.mp hf
 by_cases hb:0<budget m d g j
 · have ht:=nyI hS.six hp (Z₀:=akH pin s) (by rw[akI,hz]) hg he
   refine aJB (aJv pin s) fun x hx=>
    aJD hi (fun i hj=>aJK (akt i hj)
     ((akJ pin s hi i).mpr hj) (nyr.mp ha i)) ht ?_
   rw[hz,mul_comm (d+g)]
   have hq:=Nat.mul_le_mul_left (g+6) (Nat.le_of_lt_succ hx)
   unfold budget at *
   omega
 rw[Nat.eq_zero_of_not_pos hb] at hg
 have hz':=nx0 hS.gap hS.ord_le hg he
 have h0:F=0:=by
  apply nyt k w
  rw[map_zero]
  rw[hz',map_zero] at he
  exact he.symm
 rw[h0,map_zero]
 exact zero_mem _
def sections(E:Type)[Field E][Algebra (Polynomial k) E](S:Finset Shape)
  (pin msg:ι→k)(d g w m j:ℕ):=
 axa E S d w (budget m d g j) (permits pin msg m)
theorem proper(hs:Limits S a w d)(hi:Aligned pin msg aaR jets d g)
  (m j:ℕ):aCN aaR jets a w (j+1) (sections E S pin msg d g w m j):=by
 refine⟨nyH hs,?_⟩
 intro R hR t ht
 have hb:sections E S pin msg d g w m j≤(afE (jets t) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,⟨hf,ha⟩,rfl⟩
  obtain⟨P,s,hj,hp,hz,hh⟩:=hi.2 t ht
  rw[hj]
  exact nye hs hi.1 hp hz hh hf ha
 exact hb hR
theorem nyF(hs:Limits S a w d)(hi:Aligned pin msg aaR jets d g)
  (hl:aaR.Nonempty)(m:ℕ):
  finrank k (source S d w (m*(d+g)) (permits pin msg m)) ≤
   (g+6)*∑j∈range a,finrank E (sections E S pin msg d g w m j):=by
 apply aid (fun n=>finrank k (source S d w n (permits pin msg m)))
  (fun j=>finrank E (sections E S pin msg d g w m j)) (m*(d+g)) (g+6) a
 · rw[empty hs,finrank_bot]
 · intro j i hj
   haveI:Module.Finite E (axa E S d w (budget m d g j) (permits pin msg m)):=
    Submodule.finiteDimensional_of_le (nyH hs)
   exact step (t:=budget m d g j) hj E (permits pin msg m)
 rw[(proper hs hi m a).small (Nat.lt_succ_self _) hl,finrank_bot]
theorem nyi(hs:Limits S a w d)
  (hf:F∈frame k S d w h)(hdeg:132080≤d)
  (hsmall:h+2*w+(a+w)*102332<2130706433):
  aeU k (toE F):=by
 refine⟨F,a+w,h+2*w,⟨?_,?_⟩,hsmall,rfl⟩
 · obtain⟨G,hg,he⟩:=azZ.mp hf
   intro x hx
   exact(Nat.add_le_add_left (Nat.mul_le_mul_right x.degree hdeg) _).trans
    (nxS hs.lower hs.ord_le hg he hx).le
 intro x hx
 obtain⟨G,hg,he⟩:=azZ.mp hf
 obtain⟨ha,hw⟩:=hs.bound x (nxT hs.lower hg he hx)
 exact Nat.add_le_add ha hw
theorem nyG(hs:Limits S a 3284 d)(hi:Aligned pin msg aaR jets d g)
  (hdeg:132080≤d)(hsmall:m*(d+g)+2*3284+(a+3284)*102332<2130706433)
  (j:ℕ):sections E S pin msg d g 3284 m j ≤
   Submodule.span E {F | aEs k aaR jets a (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,⟨hf,ha⟩,rfl⟩
 refine⟨(aCi.mp (nyf (E:=E) hs hf)).1,
  Finset.sup_le_iff.mp (aCi.mp (nyf (E:=E) hs hf)).2,
  nyi hs hf hdeg (by unfold budget;omega),?_⟩
 intro t ht
 obtain⟨P,s,hj,hp,hz,hh⟩:=hi.2 t ht
 rw[hj]
 exact nye hs hi.1 hp hz hh hf ha
def mass(S:Finset Shape)(d h:ℕ):= ∑x∈S,(h-d*x.degree+2*ord x)
theorem net(hs:Limits S a w d)(hh:d*a≤h):
  fee S w+mass S d h=agE S d w h:=by
 rw[fee,mass,←sum_add_distrib,agE]
 apply sum_congr rfl
 intro x hx
 obtain⟨he,ho⟩:=hs.bound x hx
 have hd:=(Nat.mul_le_mul_left d he).trans hh
 rw[width]
 omega
theorem eligible[Fintype ι](pin msg:ι→k){B L:ℕ}(hs:Limits S a w d)
  (hh:d*a≤h)(cost:∀α β:k, ∀V:Submodule k (ahI k),(∀F∈V,F.support⊆S) →
   finrank k (V.map (aFD α β m))≤B)
  (bhu:Fintype.card ι*B+L≤ mass S d h):
  L≤finrank k (source S d w h (permits pin msg m)):=by
 have hr:=nmm pin msg hs.lower d w h m cost
 rw[←net hs hh] at hr
 omega
variable{σ:ℚ}{L:ℕ}
theorem nyg(hs:Limits S a w d)(hi:Aligned pin msg aaR jets d g)
  (hl:aaR.Nonempty)
  (hb:L≤finrank k (source S d w (m*(d+g)) (permits pin msg m)))
  (hq:((g+6:ℕ):ℚ)*σ≤L):
  σ≤((∑j∈range a,finrank E (sections E S pin msg d g w m j):ℕ):ℚ):=by
 have hr:=hb.trans (nyF hs hi hl m)
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<((g+6:ℕ):ℚ) by positivity)
 exact hq.trans (by exact_mod_cast hr)
def nwl(hs:Limits S a w d)(hi:Aligned pin msg aaR jets d g)
  (hl:aaR.Nonempty)
  (hb:L≤finrank k (source S d w (m*(d+g)) (permits pin msg m)))
  (hq:((g+6:ℕ):ℚ)*σ≤L):
  aCO aaR jets a w a (fun _ _=>True) σ where
 aDZ:=sections E S pin msg d g w m
 proper:=fun j _=>proper hs hi m j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=nyg hs hi hl hb hq
def nwm(hs:Limits S a 3284 d)(hi:Aligned pin msg aaR jets d g)
  (hl:aaR.Nonempty)
  (hb:L≤finrank k (source S d 3284 (m*(d+g)) (permits pin msg m)))
  (hdeg:132080≤d)(hsmall:m*(d+g)+2*3284+(a+3284)*102332<2130706433)
  (hq:((g+6:ℕ):ℚ)*σ≤L):
  aCO aaR jets a 3284 a (aEs k aaR jets a) σ where
 aDZ:=sections E S pin msg d g 3284 m
 proper:=fun j _=>proper hs hi m j
 rows:=fun j _=>nyG hs hi hdeg hsmall j
 lower:=nyg hs hi hl hb hq
end aaa.adI.nwc
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk
open aaa.adI MvPolynomial Finset Module
open scoped Classical Pointwise
variable{n a w z p r m L d H:ℕ}{cutFrame:nwn}
theorem nxg(x y:Shape)(hy:∀f:Fin 4→ℕ,Monotone f →
  Finsupp.weight f y≤Finsupp.weight f x) (i j k l:ℕ)
  (hi:i≤j)(hj:j≤k)(hk:k≤l):
  y 0*i+y 1*j+y 2*k+y 3*l≤x 0*i+x 1*j+x 2*k+x 3*l:=by
 have hf:Monotone (![i,j,k,l]:Fin 4→ℕ):=by
  intro u v hu
  fin_cases u<;>fin_cases v<;>simp at *<;>omega
 have ht:=hy _ hf
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum] at ht
 simpa[Fin.sum_univ_succ,smul_eq_mul,add_assoc] using ht
theorem lower(n w:ℕ)(cutFrame:nwn)(L:ℕ):
  nwc.aOK (tiles n w cutFrame L):=by
 intro x hx y hy
 obtain⟨ha,hw,hc,hl⟩:=afH.mp hx
 have h₀:y.degree≤x.degree:=by
  rw[Finsupp.degree_eq_weight_one]
  exact hy _ (fun _ _ _=>le_rfl)
 have h₁:ord y≤ord x:=hy Fin.val (fun _ _ h=>h)
 have h₂:=nxg x y hy 0 0 0 1 Dp Dp Dp
 have h₃:=nxg x y hy 0 0 1 1 Dp Dp Dp
 have h₄:=nxg x y hy 0 0 1 2 Dp Dp Dp
 have h₅:=nxg x y hy 0 1 1 1 Dp Dp Dp
 obtain⟨z,p,r,hd,hp,hr,_,hmore⟩:=nxk hc w 0 0 0
 exact afH.mpr ⟨h₀.trans ha,h₁.trans hw,hmore _ _ (by omega) (by omega) (by omega),by omega⟩
theorem aEO(h₁:2*w≤d)(h₂:6≤d):
  nwc.Limits (tiles n w cutFrame L) n w d:=
 ⟨lower n w cutFrame L,fun _ hx=>⟨(afH.mp hx).1,(afH.mp hx).2.1⟩,h₁,h₂⟩
variable{ι k:Type} [Field k]
theorem cost(α β:k)(V:Submodule k (ahI k))(hv:∀F∈V,F.support⊆tiles n w cutFrame L):
  finrank k (V.map (aFD α β m))≤aav n w cutFrame L m:=by
 have ht:V.map (aFD α β m)≤targets α n w cutFrame L m:=by
  rintro _ ⟨F,hF,rfl⟩
  rw[F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun _ hx=>bfW α β m (hv F hF hx) _
 exact(Submodule.finrank_mono ht).trans (bgc ..)
theorem bound[CharP k 2130706433][Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144)
  {B M b:ℕ}(h₁:2*w≤d)(h₂:6≤d)(h₃:d*n≤H)
  (hb:aav n w cutFrame L m=B)(hv:nwc.mass (tiles n w cutFrame L) d H=M)
  (hs:262144*B+b≤M):
  b≤finrank k (nwc.source (tiles n w cutFrame L) d w H (nwc.permits pin msg m)):=by
 refine nwc.eligible pin msg (aEO h₁ h₂) h₃ cost ?_
 rw[hi,hb,hv]
 exact hs
theorem nwy(n w z p r L d H:ℕ)(hr:r≤2*z+1):
  nwc.mass (tiles n w (base z p r hr) L) d H =
  nwc.mass (Tilt.tiles n w z p r L) d H:=by
 rw[tiles,nxi]<;>rfl
theorem nxf(n w L d H:ℕ)(cutFrame:nwn)(z p r:ℕ)
  (hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1):
  nwc.mass (tiles n w (plus cutFrame z p r hz hp hr hn) L) d H +
   nwc.mass (Tilt.tiles n w cutFrame.nxl p cutFrame.R L) d H =
  nwc.mass (tiles n w cutFrame L) d H+nwc.mass (Tilt.tiles n w z p r L) d H:=by
 unfold nwc.mass
 simp only[tiles,nxi,sum_filter,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 by_cases he:cutFrame.gx5 (x 2) (x 3)<;>by_cases hv:nxh z p r (x 2) (x 3) <;>
  simp[pass,plus,he,hv,nxe hz hp hr]
theorem nwz(cutFrame cutMore:nwn)(z p r nxl R:ℕ)
  (hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1)
  (hY:cutMore=plus cutFrame z p r hz hp hr hn)(hZ:cutFrame.nxl=nxl)(hR:cutFrame.R=R)
  {n w L K H a b c d:ℕ}
  (h₀:nwc.mass (tiles n w cutFrame L) K H=a)
  (h₁:nwc.mass (Tilt.tiles n w z p r L) K H=b)
  (h₂:nwc.mass (Tilt.tiles n w nxl p R L) K H=c)(h₃:a+b=d+c):
  nwc.mass (tiles n w cutMore L) K H=d:=by
 subst cutMore nxl R
 have h:=nxf n w L K H cutFrame z p r hz hp hr hn
 rw[h₀,h₁,h₂] at h
 exact nxj h h₃
theorem nwS{v t q:ℕ}
  (hv:Tilt.volume n w z p r L d H=v)
  (ht:(∑x∈Tilt.tiles n w z p r L,adI.ord x)=t)
  (hq:v+2*t=q):nwc.mass (Tilt.tiles n w z p r L) d H=q:=by
 rw[nwc.mass,sum_add_distrib,←mul_sum,ht,←hq]
 exact congrArg (·+2*t) hv
end aaa.adH.Tilt.nwk
end
end
section
/-! First moment of the weight on one face of the four-variable box.
Fixing g = x₁+x₂+x₃ and j = x₃ gives weight g+i+2j for i = x₂.
The upper bound on i switches once, from h−j to s−2j. -/
noncomputable section
namespace aaa.adH.Tilt
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR
open scoped Classical
variable{a w z p R L N:ℕ}
/-- Six times the sum over 0 ≤ j < r, 0 ≤ i ≤ h−j. -/
private def nx1(g h r:ℕ):=
 3*r*(h*(h+2*g+r)+3*(g+r)-(2+r*(g+r)))
/-- Six times the sum over 0 ≤ j < n, 0 ≤ i ≤ s−2j. -/
private def nx8(g s n:ℕ):=
 n*(3*((s+1)*(s+2*g)+3*n+2*g)-(5+n*(6*g+4*n)))
/-- Contribution of the complete g slice, including all choices of x₀. -/
def nx5(a w z p R L g:ℕ):=
 let h:=min g p
 let s:=min R (w-g)
 let n:=bhE z h s+1
 let r:=min n (s+1-h)
 (nx4 a L g+1)*((nx1 g h r+nx8 g s n-nx8 g s r)/6)
private theorem nyc(g j k:ℕ):
  6*(∑i∈range (k+1),(g+i+2*j))=3*(k+1)*(2*g+k+4*j):=by
 have ht:=sum_range_id_mul_two (k+1)
 rw[Nat.add_sub_cancel] at ht
 rw[sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range]
 simp only[nsmul_eq_mul,Nat.cast_id]
 calc
  _=6*((k+1)*g)+3*((∑i∈range (k+1),i)*2)+6*((k+1)*(2*j)):=by ring
  _=_:=by rw[ht];ring
private theorem nyb(f P Q:ℕ→ℕ)(n:ℕ)
  (hz:Q 0=P 0)
  (hs:∀i<n,P i+6*f i+Q (i+1)=P (i+1)+Q i):
  6*(∑j∈range n,f j)=P n-Q n:=by
 suffices he:6*(∑j∈range n,f j)+Q n=P n by omega
 induction n with
 | zero=>simp[hz]
 | succ n ih=>
  have step:=hs n (Nat.lt_succ_self n)
  have prev:=ih (fun i hi=>hs i (Nat.lt_succ_of_lt hi))
  rw[sum_range_succ,Nat.mul_add]
  omega
private theorem nx2(g h r:ℕ)(hr:r≤h+1):
  6*(∑j∈range r, ∑i∈range (h-j+1),(g+i+2*j))=nx1 g h r:=by
 unfold nx1
 rw[Nat.mul_sub]
 refine nyb _ (fun i=>3*i*(h*(h+2*g+i)+3*(g+i)))
  (fun i=>3*i*(2+i*(g+i))) r (by simp) ?_
 intro j hj
 rw[nyc]
 have he:j≤h:=by omega
 obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le he
 rw[Nat.add_sub_cancel_left]
 ring
private theorem nx9(g s n:ℕ)(hn:n≤ s/2+1):
  6*(∑j∈range n, ∑i∈range (s-2*j+1),(g+i+2*j))=nx8 g s n:=by
 unfold nx8
 rw[Nat.mul_sub]
 refine nyb _ (fun i=>i*(3*((s+1)*(s+2*g)+3*i+2*g)))
  (fun i=>i*(5+i*(6*g+4*i))) n (by simp) ?_
 intro j hj
 rw[nyc]
 have he:2*j≤ s:=by omega
 obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le he
 rw[Nat.add_sub_cancel_left]
 ring
private theorem nya(g z h s:ℕ):
  (∑j∈range (bhE z h s+1), ∑i∈range (gcv h s j+1),(g+i+2*j)) =
   let n:=bhE z h s+1
   let r:=min n (s+1-h)
   (nx1 g h r+nx8 g s n-nx8 g s r)/6:=by
 let n:=bhE z h s+1
 let r:=min n (s+1-h)
 let F (j:ℕ):= ∑i∈range (gcv h s j+1),(g+i+2*j)
 let B (j:ℕ):= ∑i∈range (h-j+1),(g+i+2*j)
 let C (j:ℕ):= ∑i∈range (s-2*j+1),(g+i+2*j)
 have hr:r≤n:=min_le_left ..
 have hl:(∑j∈range r,F j)= ∑j∈range r,B j:=by
  refine sum_congr rfl fun j hj=> ?_
  rw[mem_range] at hj
  have he:gcv h s j=h-j:=by unfold gcv;unfold r at hj;omega
  simp only[F,B,he]
 have ht:(∑j∈Ico r n,F j)= ∑j∈Ico r n,C j:=by
  refine sum_congr rfl fun j hj=> ?_
  rw[mem_Ico] at hj
  have he:gcv h s j=s-2*j:=by unfold gcv;unfold r at hj;omega
  simp only[F,C,he]
 have eq:(∑j∈range n,F j)+(∑j∈range r,C j) =
   (∑j∈range r,B j)+(∑j∈range n,C j):=by
  rw[←sum_range_add_sum_Ico F hr, ←sum_range_add_sum_Ico C hr,hl,ht]
  ac_rfl
 have h₀:r≤h+1:=by unfold r n bhE;omega
 have h₁:n≤ s/2+1:=by unfold n bhE;omega
 have e:=congrArg (6 * ·) eq
 unfold B C at e
 rw[Nat.mul_add,Nat.mul_add,nx2 g h r h₀,nx9 g s n h₁,
   nx9 g s r (hr.trans h₁)] at e
 change (∑j∈range n,F j)=(nx1 g h r+nx8 g s n-nx8 g s r)/6
 omega
private theorem nx6(ha:w≤a)(hl:2*w≤L):
  (∑x∈tiles a w z p R L,adI.ord x) =
   ∑g∈range (w+1),
    ∑j∈range (bhE z (min g p) (min R (w-g))+1),
     ∑i∈range (gcv (min g p) (min R (w-g)) j+1),
      ∑_k∈range (nx4 a L g+1),(g+i+2*j):=by
 have e:(∑x∈tiles a w z p R L,adI.ord x) =
   ∑x∈nx3 a w z p R L,(x.1+x.2.2.1+2*x.2.1):=by
  refine sum_bij' (fun x _=>indexOf x) (fun x _=>nx7 x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw[afH,ad8,adW] at hx
    simp only[indexOf,nx3,mem_sigma,mem_range,bhE,gcv,nx4]
    omega
  · rintro ⟨g,j,i,k⟩ hx
    simp only[nx3,mem_sigma,mem_range,bhE,gcv,nx4] at hx
    rw[afH,ad8,adW]
    change k+(g-i-j)+i+j≤a∧(g-i-j)+2*i+3*j≤w∧j≤z∧i+j≤p ∧
     i+2*j≤R∧k+(g-i-j)+i+j+((g-i-j)+i+j)≤L
    omega
  · intro x hx
    ext i
    fin_cases i
    · rfl
    · change x 1+x 2+x 3-x 2-x 3=x 1
      omega
    · rfl
    · rfl
  · rintro ⟨g,j,i,k⟩ hx
    simp only[nx3,mem_sigma,mem_range,bhE,gcv,nx4] at hx
    change (⟨g-i-j+i+j,j,i,k⟩:Indices)=_
    rw[show g-i-j+i+j=g by omega]
  intro x _
  rw[ad8]
  change x 1+2*x 2+3*x 3=x 1+x 2+x 3+x 2+2*x 3
  omega
 rw[e]
 simp only[nx3,sum_sigma]
theorem nwN(ha:w≤a)(hl:2*w≤L)
  (hs:rectangle (nx5 a w z p R L) (w+1) 256=N):
  (∑x∈tiles a w z p R L,adI.ord x)=N:=by
 rw[nx6 ha hl, ←hs,gcE]
 refine sum_congr rfl fun g _=> ?_
 simp only[sum_const,card_range,nsmul_eq_mul,Nat.cast_id, ←mul_sum]
 rw[nya]
 rfl
end aaa.adH.Tilt
end
end
section
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace aaa.adH.Tilt.FacetGrid20
open Finset Polynomial
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z R L N : ℕ}

-- Exact Newton quadrature, with the stride decomposition from BevelQuartic.
def blP (n a b c d e : ℤ) :=
  120*n*a + 60*n*(n-1)*(b-a) + 20*n*(n-1)*(n-2)*(c-2*b+a) +
    5*n*(n-1)*(n-2)*(n-3)*(d-3*c+3*b-a) +
    n*(n-1)*(n-2)*(n-3)*(n-4)*(e-4*d+6*c-4*b+a)

theorem blQ (a b c d e : ℤ) (n : ℕ) :
    let f := fun k : ℕ => a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4
    120*(∑ k ∈ range n,f k) = blP n (f 0) (f 1) (f 2) (f 3) (f 4) := by
  dsimp only
  induction n with
  | zero => simp [blP]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold blP
    push_cast
    ring

def blR (f : ℕ → ℤ) (n : ℕ) :=
  blP n (f 0) (f 1) (f 2) (f 3) (f 4)

def many (n h r : ℕ) := (n+h-1-r)/h

theorem adG (hh : 0<h) (hr : r<h) :
    k<many n h r ↔ r+h*k<n := by
  unfold many
  rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le hh,Nat.succ_mul,Nat.mul_comm k]
  omega

theorem blT (f : ℕ → ℤ) (hh : 0<h) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      ∑ r ∈ range h,∑ k ∈ range (many n h r),f (r+h*k) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun z _ => z.1+h*z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,k⟩ hk
    rw [mem_sigma,mem_range,mem_range] at hk
    exact mem_range.mpr ((adG hh hk.1).mp hk.2)
  · rintro ⟨r,k⟩ hk ⟨s,j⟩ hj he
    simp only [mem_sigma,mem_range] at hk hj
    change r+h*k=s+h*j at he
    have hs := congrArg (·%h) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk.1,
      Nat.mod_eq_of_lt hj.1] at hs
    subst s
    exact congrArg (Sigma.mk r) (Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he))
  · intro k hk
    have hr : k%h<h := Nat.mod_lt _ hh
    have he := Nat.mod_add_div k h
    refine ⟨⟨k%h,k/h⟩,mem_sigma.mpr ⟨mem_range.mpr hr,mem_range.mpr ((adG hh hr).mpr ?_)⟩,he⟩
    rw [he]
    exact mem_range.mp hk



/-- On this initial interval the sample function agrees with a polynomial of
degree at most d. There are no assumptions on its values outside the interval. -/
def Span (n d : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ P : ℤ[X], P.natDegree ≤ d ∧ ∀ k<n, f k = P.eval (k:ℤ)

namespace Span
variable {f g : ℕ → ℤ}
theorem ct (n : ℕ) (x : ℤ) : Span n 0 (fun _ => x) :=
  ⟨C x,by simp,fun k _ => by simp⟩
theorem add (hf : Span n a f) (hg : Span n b g) :
    Span n (max a b) (fun k => f k + g k) := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨Q,hQ,hg⟩ := hg
  exact ⟨P+Q,(natDegree_add_le ..).trans (max_le_max hP hQ),
    fun k hk => by dsimp only;rw [hf k hk,hg k hk,eval_add]⟩
theorem sub (hf : Span n a f) (hg : Span n b g) :
    Span n (max a b) (fun k => f k - g k) := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨Q,hQ,hg⟩ := hg
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le_max hP hQ),
    fun k hk => by dsimp only;rw [hf k hk,hg k hk,eval_sub]⟩
theorem mul (hf : Span n a f) (hg : Span n b g) :
    Span n (a+b) (fun k => f k * g k) := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨Q,hQ,hg⟩ := hg
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hP hQ),
    fun k hk => by dsimp only;rw [hf k hk,hg k hk,eval_mul]⟩
theorem sq (hf : Span n a f) : Span n (2*a) (fun k => f k ^ 2) := by
  obtain ⟨P,hP,hf⟩ := hf
  exact ⟨P^2,natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hP),
    fun k hk => by dsimp only;rw [hf k hk,eval_pow]⟩
theorem congr (hf : Span n a f) (he : ∀ k<n, g k = f k) : Span n a g := by
  obtain ⟨P,hP,hf⟩ := hf
  exact ⟨P,hP,fun k hk => (he k hk).trans (hf k hk)⟩

theorem exact_sum (hf : Span n 4 f) :
    120 * (∑ k ∈ range n, f k) = blR f n := by
  by_cases h : n≤4
  · interval_cases n <;> simp only [sum_range_succ,sum_range_zero,blR,blP] <;> push_cast <;> ring
  obtain ⟨P,hP,hf⟩ := hf
  let g := fun k : ℕ => P.coeff 0 + P.coeff 1 * (k:ℤ) + P.coeff 2 * (k:ℤ)^2 +
      P.coeff 3 * (k:ℤ)^3 + P.coeff 4 * (k:ℤ)^4
  have he (k : ℕ) (hk : k<n) : f k = g k := by
    rw [hf k hk,eval_eq_sum_range' (n:=5) (by omega)]
    simp [sum_range_succ,g]
  rw [sum_congr rfl (fun k hk => he k (mem_range.mp hk))]
  unfold blR
  rw [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega)]
  exact blQ _ _ _ _ _ n
end Span

def Linear (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ a b : ℤ, ∀ k<n, (f k:ℤ) = a+b*k

def Gate (n : ℕ) (f g : ℕ → ℕ) : Bool :=
  decide ((f 0≤g 0 ∧ f (n-1)≤g (n-1)) ∨ (g 0≤f 0 ∧ g (n-1)≤f (n-1)))

namespace Linear
variable {f g : ℕ → ℕ}

theorem ct (n c : ℕ) : Linear n (fun _ => c) :=
  ⟨c,0,fun k _ => by simp⟩
theorem asC (n i : ℕ) : Linear n (fun k => i+2*k) :=
  ⟨i,2,fun k _ => by simp⟩
theorem polynomial (hf : Linear n f) : Span n 1 (fun k => (f k:ℤ)) := by
  obtain ⟨a,b,hf⟩ := hf
  refine ⟨C a + C b * Polynomial.X,(natDegree_add_le ..).trans ?_,fun k hk => by dsimp only;rw [hf k hk];simp⟩
  exact max_le (by simp) (natDegree_mul_le.trans (by simp))
theorem add (hf : Linear n f) (hg : Linear n g) : Linear n (fun k => f k+g k) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  exact ⟨a+c,b+d,fun k hk => by dsimp only;rw [Nat.cast_add,hf k hk,hg k hk];ring⟩

theorem compare (hf : Linear n f) (hg : Linear n g)
    (h : f 0≤g 0 ∧ f (n-1)≤g (n-1)) (k : ℕ) (hk : k<n) : f k≤g k := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  have h₀ : a≤c := by
    have h₁ := hf 0 (by omega)
    have h₂ := hg 0 (by omega)
    simp only [Nat.cast_zero,mul_zero,add_zero] at h₁ h₂
    omega
  have h₁ : a+b*((n-1:ℕ):ℤ)≤c+d*((n-1:ℕ):ℤ) := by
    rw [←hf _ (by omega),←hg _ (by omega)]
    exact_mod_cast h.2
  apply Int.ofNat_le.mp
  rw [hf k hk,hg k hk]
  rcases le_total b d with hbd|hbd
  · exact add_le_add h₀ (mul_le_mul_of_nonneg_right hbd (by omega))
  have ht := mul_le_mul_of_nonneg_left (show (k:ℤ)≤((n-1:ℕ):ℤ) by omega)
    (sub_nonneg.mpr hbd)
  linarith only [h₁,ht]

theorem lesser (hf : Linear n f) (hg : Linear n g) (hok : Gate n f g) :
    Linear n (fun k => min (f k) (g k)) := by
  unfold Gate at hok
  rcases of_decide_eq_true hok with h|h
  · have hh := hf.compare hg h
    obtain ⟨a,b,hf⟩ := hf
    exact ⟨a,b,fun k hk => by dsimp only;rw [min_eq_left (hh k hk),hf k hk]⟩
  · have hh := hg.compare hf h
    obtain ⟨a,b,hg⟩ := hg
    exact ⟨a,b,fun k hk => by dsimp only;rw [min_eq_right (hh k hk),hg k hk]⟩

theorem sub (hf : Linear n f) (hg : Linear n g) (hok : Gate n f g) :
    Linear n (fun k => f k-g k) := by
  unfold Gate at hok
  rcases of_decide_eq_true hok with h|h
  · exact ⟨0,0,fun k hk => by simp [Nat.sub_eq_zero_of_le (hf.compare hg h k hk)]⟩
  · have hh := hg.compare hf h
    obtain ⟨a,b,hf⟩ := hf
    obtain ⟨c,d,hg⟩ := hg
    exact ⟨a-c,b-d,fun k hk => by dsimp only;rw [Nat.cast_sub (hh k hk),hf k hk,hg k hk];ring⟩
end Linear

end aaa.adH.Tilt.FacetGrid20
end

set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.FacetGrid20
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z R L N : ℕ}


def ai4 (ok : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  ok i (many (j-i) 2 0) && ok (i+1) (many (j-i) 2 1)

def advance (f : ℕ → ℤ) (i j : ℕ) : ℤ :=
  blR (fun k => f (i+2*k)) (many (j-i) 2 0) +
    blR (fun k => f (i+1+2*k)) (many (j-i) 2 1)

def aTI (ok : ℕ → ℕ → Bool) (w : ℕ) : ℕ → List ℕ → Bool
  | i,[] => ai4 ok i w
  | i,j::js => decide (i ≤ j ∧ j ≤ w) && ai4 ok i j && aTI ok w j js

def combine (f : ℕ → ℤ) (w : ℕ) : ℕ → List ℕ → ℤ
  | i,[] => advance f i w
  | i,j::js => advance f i j + combine f w j js

def Conforms (w : ℕ) (f : ℕ → ℤ) (ok : ℕ → ℕ → Bool) :=
  ∀ i n, (∀ k<n, i+2*k<w) → ok i n → Span n 4 (fun k => f (i+2*k))

theorem advance_eq {f : ℕ → ℤ} {ok : ℕ → ℕ → Bool}
    (hf : Conforms w f ok) (hj : j ≤ w) (he : ai4 ok i j) :
    120 * (∑ t ∈ Ico i j, f t) = advance f i j := by
  have h (r : ℕ) (hr : r<2) (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<w := by
    have hp := (adG (by decide : 0<2) hr).mp hk
    omega
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp he
  have hs₀ := (hf _ _ (h 0 (by decide)) h₀).exact_sum
  have hs₁ := (hf _ _ (h 1 (by decide)) h₁).exact_sum
  rw [sum_Ico_eq_sum_range,blT _ (by decide : 0<2),sum_range_succ,sum_range_one,mul_add]
  simp only [←add_assoc,Nat.add_zero] at hs₀ ⊢
  exact congrArg₂ (·+·) hs₀ hs₁

theorem combine_eq {f : ℕ → ℤ} {ok : ℕ → ℕ → Bool} (hf : Conforms w f ok)
    {js : List ℕ} (he : aTI ok w i js) :
    120 * (∑ t ∈ Ico i w, f t) = combine f w i js := by
  induction js generalizing i with
  | nil => exact advance_eq hf le_rfl he
  | cons j js ih =>
    simp only [aTI,Bool.and_eq_true,decide_eq_true_eq] at he
    rw [←sum_Ico_consecutive f he.1.1.1 he.1.1.2,mul_add,advance_eq hf he.1.1.2 he.1.2,ih he.2,combine]

theorem run_eq {f : ℕ → ℤ} {ok : ℕ → ℕ → Bool} (hf : Conforms w f ok)
    {js : List ℕ} (he : aTI ok w 0 js) :
    120 * (∑ t ∈ range w, f t) = combine f w 0 js := by
  simpa only [Nat.Ico_zero_eq_range] using combine_eq hf he


theorem slab_poly {D x t : ℕ → ℕ} (hD : Linear n D) (hx : Linear n x) (ht : Linear n t) (m : ℤ) :
    Span n 4 (fun k => gcF m (D k) (x k) (t k)) := by
  have o := Span.ct n 1
  have d := hD.polynomial
  have r := hx.polynomial
  have u := ht.polynomial
  have M := Span.ct n m
  have a := ((((((Span.ct n 3).mul M).mul (M.add o)).add
      ((Span.ct n 6).mul (d.sq.sub (M.mul d)))).add
      (((Span.ct n 3).mul (d.sub M)).mul r)).add
      (r.mul (((Span.ct n 2).mul r).add o)))
  have b := ((Span.ct n 6).mul (r.add o)).mul a
  have c := ((Span.ct n 3).mul (((Span.ct n 2).mul a).add
    ((r.add o).mul (((Span.ct n 5).mul r).add (Span.ct n 2))))).mul (u.sub o)
  have e := ((((Span.ct n 18).mul r).add (Span.ct n 12)).mul (u.sub o)).mul
      (((Span.ct n 2).mul u).sub o)
  have l := ((Span.ct n 24).mul u).mul (u.sub o).sq
  exact u.mul (((b.sub c).add e).sub l)

def r8e (m G B Z₁ j : ℕ) :=
  gcF m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₁-j)+1:ℕ)

def fee_gate (B Z₁ i n : ℕ) : Bool :=
  Gate n (fun k => (B-(i+2*k))/2) (fun k => Z₁-(i+2*k))

theorem fee_conforms (m G B Z₁ : ℕ) :
    Conforms (min B Z₁+1) (r8e m G B Z₁) (fee_gate B Z₁) := by
  intro i n he hg
  have hD := (Linear.ct n G).add (Linear.asC n i)
  have hx : Linear n (fun k => B-(i+2*k)) :=
    ⟨(B:ℤ)-i,-2,fun k hk => by have h := he k hk;dsimp only;omega⟩
  have hv : Linear n (fun k => Z₁-(i+2*k)) :=
    ⟨(Z₁:ℤ)-i,-2,fun k hk => by have h := he k hk;dsimp only;omega⟩
  have hh : Linear n (fun k => (B-(i+2*k))/2) :=
    ⟨((B-i)/2:ℕ),-1,fun k hk => by have h := he k hk;dsimp only;omega⟩
  exact slab_poly hD hx ((hh.lesser hv hg).add (Linear.ct n 1)) m

theorem packed_fast {w z p R m C : ℕ} (js : List ℕ)
    (he : let B:=w+z-(2*R+2); let Z₁:=p+z-(R+1)
          aTI (fee_gate B Z₁) (min B Z₁+1) 0 js)
    (hn : let B:=w+z-(2*R+2); let Z₁:=p+z-(R+1)
          combine (r8e m (R+1-z) B Z₁) (min B Z₁+1) 0 js = 120*(36*(C:ℤ))) :
    gcx w z p R m = 36*(C:ℤ) := by
  let B:=w+z-(2*R+2)
  let Z₁:=p+z-(R+1)
  let G:=R+1-z
  have hsum := run_eq (fee_conforms m G B Z₁) (js:=js) he
  have h : 120 * (∑ t ∈ range (min B Z₁+1), r8e m G B Z₁ t) = 120*(36*(C:ℤ)) :=
    hsum.trans hn
  rw [bky,vdM,vdI,mul_sum]
  simp_rw [vdL]
  exact mul_left_cancel₀ (by decide : (120:ℤ) ≠ 0) h

end aaa.adH.Tilt.FacetGrid20
end


set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.FacetGrid20
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z R L N : ℕ}


/-- Every minimum, saturation and parity branch has an affine representative
on this residue class, as certified by testing both endpoints. -/
def face_gate (a w z p R L i n : ℕ) : Bool :=
  let g := fun k => i+2*k
  let h := fun k => min (g k) p
  let s := fun k => min R (w-g k)
  let l := fun k => bhE z (h k) (s k)
  Gate n g (fun _ => p) &&
    Gate n (fun _ => R) (fun k => w-g k) &&
    Gate n h (fun k => s k / 2) &&
    Gate n (fun _ => z) (fun k => min (h k) (s k / 2)) &&
    Gate n (fun k => s k+1) h &&
    Gate n (fun k => l k+1) (fun k => s k+1-h k) &&
    Gate n (fun k => a-g k) (fun k => L-2*g k)

structure Face (a w z p R L i n : ℕ) : Prop where
  ag : Linear n (fun k => i+2*k)
  ah : Linear n (fun k => min (i+2*k) p)
  as₁ : Linear n (fun k => min R (w-(i+2*k)))
  al : Linear n (fun k => bhE z (min (i+2*k) p) (min R (w-(i+2*k))))
  ar : Linear n (fun k => min (bhE z (min (i+2*k) p) (min R (w-(i+2*k)))+1)
    (min R (w-(i+2*k))+1-min (i+2*k) p))
  ae : Linear n (fun k => nx4 a L (i+2*k))

theorem face (ha : w ≤ a) (hl : 2*w ≤ L) (he : ∀ k<n, i+2*k<w+1)
    (hg : face_gate a w z p R L i n) : Face a w z p R L i n := by
  simp only [face_gate,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := hg
  have hf := Linear.asC n i
  have hh := hf.lesser (Linear.ct n p) h₁
  have hw : Linear n (fun k => w-(i+2*k)) :=
    ⟨(w:ℤ)-i,-2,fun k hk => by have h := he k hk;dsimp only;omega⟩
  have hs := (Linear.ct n R).lesser hw h₂
  have ht : Linear n (fun k => min R (w-(i+2*k))/2) := by
    unfold Gate at h₂
    rcases of_decide_eq_true h₂ with h|h
    · have hm := (Linear.ct n R).compare hw h
      refine ⟨(R/2:ℕ),0,fun k hk => ?_⟩
      simp only [min_eq_left (hm k hk),zero_mul,add_zero]
    · have hm := hw.compare (Linear.ct n R) h
      refine ⟨((w-i)/2:ℕ),-1,fun k hk => ?_⟩
      have hw' := he k hk
      simp only [min_eq_right (hm k hk)]
      omega
  have hlast := (Linear.ct n z).lesser (hh.lesser ht h₃) h₄
  have ho := Linear.ct n 1
  have hr := (hlast.add ho).lesser ((hs.add ho).sub hh h₅) h₆
  have hA : Linear n (fun k => a-(i+2*k)) :=
    ⟨(a:ℤ)-i,-2,fun k hk => by have h := he k hk;dsimp only;omega⟩
  have hL : Linear n (fun k => L-2*(i+2*k)) :=
    ⟨(L:ℤ)-2*i,-4,fun k hk => by have h := he k hk;dsimp only;omega⟩
  exact ⟨hf,hh,hs,hlast,hr,hA.lesser hL h₇⟩

theorem recover {f : ℕ → ℕ} {ok : ℕ → ℕ → Bool} {d : ℕ} (hd : 0<d)
    (hf : Conforms (w+1) (fun i => (d:ℤ)*f i) ok) {js : List ℕ}
    (he : aTI ok (w+1) 0 js)
    (hn : combine (fun i => (d:ℤ)*f i) (w+1) 0 js = 120*((d:ℤ)*N)) :
    rectangle f (w+1) 256 = N := by
  rw [gcE]
  have heq := (run_eq hf he).trans hn
  rw [←mul_sum,←Nat.cast_sum] at heq
  exact Int.ofNat_inj.mp (mul_left_cancel₀ (by omega : (d:ℤ) ≠ 0)
    (mul_left_cancel₀ (by decide : (120:ℤ) ≠ 0) heq))
end aaa.adH.Tilt.FacetGrid20
end


set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.FacetGrid20
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z R L N : ℕ}


def mul_form (h s l r : ℤ) :=
  2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1)

theorem mul_form_eq (z h s : ℕ) :
    2*(multiplicity z h s:ℤ) =
      mul_form h s (bhE z h s) (min (bhE z h s+1) (s+1-h):ℕ) := by
  rw [←ahu]
  let l := bhE z h s
  let r := min (l+1) (s+1-h)
  let v (j : ℕ) := gcv h s j+1
  let m := ∑ j ∈ range (l+1),v j
  have hr : r ≤ l+1 := min_le_left ..
  have d4m (j : ℕ) (hj : j ∈ range (l+1)) :
      v j + 2*j + (if j < r then s+1 else 0) = s+1 + (if j < r then h+1+j else 0) := by
    rw [mem_range] at hj
    unfold v gcv r l bhE at *
    split <;> omega
  have e := sum_congr (s₁:=range (l+1)) rfl d4m
  have filt : (range (l+1)).filter (· < r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _ => s+1),←sum_filter,filt,
    sum_add_distrib (f:=fun _ => h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
  simp only [nsmul_eq_mul] at e
  have p := sum_range_id_mul_two (l+1)
  rw [Nat.add_sub_cancel] at p

  have q : (∑ j ∈ range r,(j:ℤ))*2 = (r:ℤ)*((r:ℤ)-1) := by
    by_cases h₀ : r=0
    · simp [h₀]
    have hq := sum_range_id_mul_two r
    zify [show 1 ≤ r by omega] at hq
    exact hq
  change 2*(m:ℤ) = mul_form h s l r
  unfold m mul_form
  zify at e p
  rw [Nat.cast_sum]
  linear_combination 2*e - 2*p + q

def weight_form (n d g e : ℤ) := 2*(e+1)*(n-d*g)-d*(e+1)*e

theorem weight_form_eq {g : ℕ} (he : d*(e+g) ≤ n) :
    2*(weight n d g e:ℤ) = weight_form n d g e := by
  rw [←triangle he]
  have eq : (∑ k ∈ range (e+1),(n-d*(k+g))) + d*(∑ k ∈ range (e+1),k) =
      ∑ _k ∈ range (e+1),(n-d*g) := by
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h := le_trans (Nat.mul_le_mul_left d (Nat.add_le_add_right
      (Nat.le_of_lt_succ (mem_range.mp hk)) g)) he
    rw [mul_add] at h ⊢
    omega
  have t := sum_range_id_mul_two (e+1)
  rw [Nat.add_sub_cancel] at t
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at eq

  have h₁ : d*g ≤ n := by rw [Nat.mul_add] at he;omega
  zify [h₁] at eq t
  unfold weight_form
  rw [Nat.cast_sum]
  linear_combination 2*eq - (d:ℤ)*t

theorem vol_poly {g h s l r e : ℕ → ℕ} (hg : Linear n g) (hh : Linear n h)
    (hs : Linear n s) (hl : Linear n l) (hr : Linear n r) (he : Linear n e) (N d : ℤ) :
    Span n 4 (fun k => mul_form (h k) (s k) (l k) (r k) * weight_form N d (g k) (e k)) := by
  have o := Span.ct n 1
  have t := Span.ct n 2
  have D := Span.ct n d
  have H := hh.polynomial
  have S := hs.polynomial
  have W := hl.polynomial
  have V := hr.polynomial
  have E := he.polynomial
  have A := ((t.mul (H.add o)).mul V).add (V.mul (V.sub o))
  have B := (t.mul (S.add o)).mul ((W.add o).sub V)
  have C₁ := (A.add B).sub ((t.mul W).mul (W.add o))
  have K := (t.mul (E.add o)).mul ((Span.ct n N).sub (D.mul hg.polynomial))
  exact C₁.mul (K.sub ((D.mul (E.add o)).mul E))

theorem vol_conforms (ha : w ≤ a) (hl : 2*w ≤ L) (hn : d*a ≤ N) (z p R : ℕ) :
    Conforms (w+1) (fun g => 4*(vdJ a w z p R L d N g:ℤ))
      (face_gate a w z p R L) := by
  intro i n he hg
  have h := face ha hl he hg
  refine (vol_poly h.ag h.ah h.as₁ h.al h.ar h.ae N d).congr ?_
  intro k hk
  have ht : d * (nx4 a L (i+2*k)+(i+2*k)) ≤ N := by
    refine le_trans (Nat.mul_le_mul_left d ?_) hn
    have hw := he k hk
    unfold nx4
    omega
  dsimp only [vdJ]
  rw [←mul_form_eq,←weight_form_eq ht,Nat.cast_mul]
  ring

theorem volume_fast (ha : w ≤ a) (hl : 2*w ≤ L) (hn : d*a ≤ N) {M : ℕ} (js : List ℕ)
    (he : aTI (face_gate a w z p R L) (w+1) 0 js)
    (hc : combine (fun g => 4*(vdJ a w z p R L d N g:ℤ)) (w+1) 0 js = 120*(4*(M:ℤ))) :
    volume a w z p R L d N = M :=
  nwP ha hl hn (recover (d:=4) (by decide) (vol_conforms ha hl hn z p R) he hc)
end aaa.adH.Tilt.FacetGrid20
end

set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.FacetGrid20
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z R L N : ℕ}

open aaa.adI

/-- Cast after summation, avoiding arithmetic with a truncated difference. -/
theorem signed_prefix (f : ℕ → ℕ) (P : ℕ → ℤ) (n : ℕ)
    (hz : P 0=0) (hs : ∀ i<n, P i+6*(f i:ℤ) = P (i+1)) :
    6*(↑(∑ j ∈ range n,f j):ℤ) = P n := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    have prev := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ,Nat.cast_add,mul_add,prev]
    exact hs n (Nat.lt_succ_self n)

def front (g h r : ℤ) :=
  3*r * (h*(h+2*g+r) + 3*(g+r) - (2+r*(g+r)))
def back (g s t : ℤ) :=
  t * (3*((s+1)*(s+2*g)+3*t+2*g) - (5+t*(6*g+4*t)))

theorem front_eq (g h r : ℕ) (hr : r ≤ h+1) :
    6*(↑(∑ j ∈ range r, ∑ i ∈ range (h-j+1), (g+i+2*j)):ℤ) = front g h r := by
  refine signed_prefix _ (fun j => front g h j) _ (by simp [front]) ?_
  intro j hj
  have hh := congrArg (fun t : ℕ => (t:ℤ)) (nyc g j (h-j))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  simp only [hh]
  unfold front
  push_cast [Nat.cast_sub (by omega : j≤h)]
  ring

theorem back_eq (g s n : ℕ) (hn : n ≤ s/2+1) :
    6*(↑(∑ j ∈ range n, ∑ i ∈ range (s-2*j+1), (g+i+2*j)):ℤ) = back g s n := by
  refine signed_prefix _ (fun j => back g s j) _ (by simp [back]) ?_
  intro j hj
  have hh := congrArg (fun t : ℕ => (t:ℤ)) (nyc g j (s-2*j))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  simp only [hh]
  unfold back
  push_cast [Nat.cast_sub (by omega : 2*j≤s)]
  ring

theorem band_eq (g z h s : ℕ) :
    6*(↑(∑ j ∈ range (bhE z h s+1), ∑ i ∈ range (gcv h s j+1), (g+i+2*j)):ℤ) =
      let n := bhE z h s + 1
      let r := min n (s+1-h)
      front g h r + back g s n - back g s r := by
  let n := bhE z h s + 1
  let r := min n (s+1-h)
  let F (j : ℕ) := ∑ i ∈ range (gcv h s j+1), (g+i+2*j)
  let B (j : ℕ) := ∑ i ∈ range (h-j+1), (g+i+2*j)
  let C (j : ℕ) := ∑ i ∈ range (s-2*j+1), (g+i+2*j)
  have hr : r ≤ n := min_le_left ..
  have hl : (∑ j ∈ range r, F j) = ∑ j ∈ range r, B j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have he : gcv h s j = h-j := by unfold gcv; unfold r at hj; omega
    simp only [F, B, he]
  have ht : (∑ j ∈ Ico r n, F j) = ∑ j ∈ Ico r n, C j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    have he : gcv h s j = s-2*j := by unfold gcv; unfold r at hj; omega
    simp only [F, C, he]
  have eq : (∑ j ∈ range n, F j) + (∑ j ∈ range r, C j) =
      (∑ j ∈ range r, B j) + (∑ j ∈ range n, C j) := by
    rw [← sum_range_add_sum_Ico F hr, ← sum_range_add_sum_Ico C hr, hl, ht]
    ac_rfl
  have h₀ : r ≤ h+1 := by unfold r n bhE; omega
  have h₁ : n ≤ s/2+1 := by unfold n bhE; omega

  have ht' : 6*(↑(∑ j ∈ range n,F j):ℤ) + 6*(↑(∑ j ∈ range r,C j):ℤ) =
      6*(↑(∑ j ∈ range r,B j):ℤ) + 6*(↑(∑ j ∈ range n,C j):ℤ) := by
    rw [←mul_add,←mul_add,←Nat.cast_add,←Nat.cast_add,eq]
  unfold B C at ht'
  rw [front_eq g h r h₀,back_eq g s n h₁,back_eq g s r (hr.trans h₁)] at ht'
  exact eq_sub_of_add_eq ht'

theorem asT (a w z p R L g : ℕ) :
    6*(nx5 a w z p R L g:ℤ) =
      let h := min g p
      let s := min R (w-g)
      let n := bhE z h s+1
      let r := min n (s+1-h)
      ((nx4 a L g:ℤ)+1) * (front g h r + back g s n - back g s r) := by
  have hb := nya g z (min g p) (min R (w-g))
  dsimp only [nx5] at hb ⊢
  rw [←hb,Nat.cast_mul,mul_left_comm,band_eq,Nat.cast_add,Nat.cast_one]

theorem front_poly {g h r : ℕ → ℕ} (hg : Linear n g) (hh : Linear n h)
    (hr : Linear n r) : Span n 3 (fun k => front (g k) (h k) (r k)) := by
  have t := Span.ct n 2
  have u := Span.ct n 3
  have G := hg.polynomial
  have H := hh.polynomial
  have V := hr.polynomial
  have A := (H.mul ((H.add (t.mul G)).add V)).add (u.mul (G.add V))
  exact (u.mul V).mul (A.sub (t.add (V.mul (G.add V))))

theorem back_poly {g s r : ℕ → ℕ} (hg : Linear n g) (hs : Linear n s)
    (hr : Linear n r) : Span n 3 (fun k => back (g k) (s k) (r k)) := by
  have t := Span.ct n 2
  have u := Span.ct n 3
  have G := hg.polynomial
  have S := hs.polynomial
  have V := hr.polynomial
  have A := (((S.add (Span.ct n 1)).mul (S.add (t.mul G))).add (u.mul V)).add (t.mul G)
  have B := (Span.ct n 5).add (V.mul (((Span.ct n 6).mul G).add ((Span.ct n 4).mul V)))
  exact V.mul ((u.mul A).sub B)

theorem moment_conforms (ha : w ≤ a) (hl : 2*w ≤ L) (z p R : ℕ) :
    Conforms (w+1) (fun g => 6*(nx5 a w z p R L g:ℤ))
      (face_gate a w z p R L) := by
  intro i n he hg
  have h := face ha hl he hg
  have h₁ := front_poly h.ag h.ah h.ar
  have h₂ := back_poly h.ag h.as₁ (h.al.add (Linear.ct n 1))
  have h₃ := back_poly h.ag h.as₁ h.ar
  have h₄ := (h.ae.polynomial.add (Span.ct n 1)).mul ((h₁.add h₂).sub h₃)
  exact h₄.congr fun k _ => asT a w z p R L _

theorem moment_fast (ha : w ≤ a) (hl : 2*w ≤ L) (js : List ℕ)
    (he : aTI (face_gate a w z p R L) (w+1) 0 js)
    (hc : combine (fun g => 6*(nx5 a w z p R L g:ℤ)) (w+1) 0 js = 120*(6*(N:ℤ))) :
    (∑ x ∈ tiles a w z p R L, adI.ord x) = N :=
  nwN ha hl (recover (d:=6) (by decide) (moment_conforms ha hl z p R) he hc)
end aaa.adH.Tilt.FacetGrid20
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nwt : Tilt.aav 144500 63000 15335 28078 30671 182518 107354 = 21588270074402379278535 + bgQ.correction 144500 63000 28078 107354 := by
  have hg : nwM 144500 63000 15335 28078 30671 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15335 28078 30671 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=21588270074402379278535) (C:=1401635548213101101169) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [8492] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nwT : Tilt.volume 144500 63000 15335 28078 30671 182518 132167 (107354*178276) = 5684398047009141393685919587 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [15336,28078,32329,34923,38018] (by decide +kernel) (by decide +kernel)

theorem nwU : (∑ x ∈ Tilt.tiles 144500 63000 15335 28078 30671 182518, adI.ord x) = 32938293657566431850081 :=
  FacetGrid20.moment_fast (by decide) (by decide) [15336,28078,32329,34923,38018] (by decide +kernel) (by decide +kernel)

theorem nwG : nwc.mass (Tilt.tiles 144500 63000 15335 28078 30671 182518) 132167 (107354*178276) = 5684463923596456526549619749 :=
  nwS nwT nwU (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nwu : Tilt.aav 144500 63000 14861 28078 29723 182518 107354 = 21110546438745802946779 + bgQ.correction 144500 63000 28078 107354 := by
  have hg : nwM 144500 63000 14861 28078 29723 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14861 28078 29723 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=21110546438745802946779) (C:=1744386175309198540980) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [8018] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nwV : Tilt.volume 144500 63000 14861 28078 29723 182518 132167 (107354*178276) = 5556717639906655459341926710 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [14862,28078,33277,34923,38018] (by decide +kernel) (by decide +kernel)

theorem nwW : (∑ x ∈ Tilt.tiles 144500 63000 14861 28078 29723 182518, adI.ord x) = 32016644737971179885958 :=
  FacetGrid20.moment_fast (by decide) (by decide) [14862,28078,33277,34923,38018] (by decide +kernel) (by decide +kernel)

theorem nwH : nwc.mass (Tilt.tiles 144500 63000 14861 28078 29723 182518) 132167 (107354*178276) = 5556781673196131401701698626 :=
  nwS nwV nwW (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nwv : Tilt.aav 144500 63000 15799 27365 31598 182518 107354 = 21944239026899036176585 + bgQ.correction 144500 63000 27365 107354 := by
  have hg : nwM 144500 63000 15799 27365 31598 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15799 27365 31598 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=21944239026899036176585) (C:=1090812764667892443710) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [7530] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nwX : Tilt.volume 144500 63000 15799 27365 31598 182518 132167 (107354*178276) = 5779411865972368640185135407 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [15800,27365,31402,35636,38018] (by decide +kernel) (by decide +kernel)

theorem nwY : (∑ x ∈ Tilt.tiles 144500 63000 15799 27365 31598 182518, adI.ord x) = 33620273853194451053526 :=
  FacetGrid20.moment_fast (by decide) (by decide) [15800,27365,31402,35636,38018] (by decide +kernel) (by decide +kernel)

theorem nwI : nwc.mass (Tilt.tiles 144500 63000 15799 27365 31598 182518) 132167 (107354*178276) = 5779479106520075029087242459 :=
  nwS nwX nwY (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nww : Tilt.aav 144500 63000 15335 27365 30671 182518 107354 = 21546570898210682556338 + bgQ.correction 144500 63000 27365 107354 := by
  have hg : nwM 144500 63000 15335 27365 30671 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15335 27365 30671 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=21546570898210682556338) (C:=1375870705255169086221) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [7066] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nwZ : Tilt.volume 144500 63000 15335 27365 30671 182518 132167 (107354*178276) = 5673370712356757596756855474 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [15336,27365,32329,35636,38018] (by decide +kernel) (by decide +kernel)

theorem nw0 : (∑ x ∈ Tilt.tiles 144500 63000 15335 27365 30671 182518, adI.ord x) = 32850933467617462600353 :=
  FacetGrid20.moment_fast (by decide) (by decide) [15336,27365,32329,35636,38018] (by decide +kernel) (by decide +kernel)

theorem nwJ : nwc.mass (Tilt.tiles 144500 63000 15335 27365 30671 182518) 132167 (107354*178276) = 5673436414223692831682056180 :=
  nwS nwZ nw0 (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nxq : Tilt.aav 144500 63000 16243 26644 32487 182518 107354 = 22192915399203161676981 + bgQ.correction 144500 63000 26644 107354 := by
  have hg : nwM 144500 63000 16243 26644 32487 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16243 26644 32487 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=22192915399203161676981) (C:=836834192248838552689) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [6532] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nxI : Tilt.volume 144500 63000 16243 26644 32487 182518 132167 (107354*178276) = 5845593210088915290467826912 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [16244,26644,30513,36357,38018] (by decide +kernel) (by decide +kernel)

theorem nxJ : (∑ x ∈ Tilt.tiles 144500 63000 16243 26644 32487 182518, adI.ord x) = 34091953783480724439651 :=
  FacetGrid20.moment_fast (by decide) (by decide) [16244,26644,30513,36357,38018] (by decide +kernel) (by decide +kernel)

theorem nxz : nwc.mass (Tilt.tiles 144500 63000 16243 26644 32487 182518) 132167 (107354*178276) = 5845661393996482251916706214 :=
  nwS nxI nxJ (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nxr : Tilt.aav 144500 63000 15799 26644 31598 182518 107354 = 21871965788665000883179 + bgQ.correction 144500 63000 26644 107354 := by
  have hg : nwM 144500 63000 15799 26644 31598 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15799 26644 31598 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=21871965788665000883179) (C:=1066761776664904328828) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [6088] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nxK : Tilt.volume 144500 63000 15799 26644 31598 182518 132167 (107354*178276) = 5760211403901044458144611856 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [15800,26644,31402,36357,38018] (by decide +kernel) (by decide +kernel)

theorem nxL : (∑ x ∈ Tilt.tiles 144500 63000 15799 26644 31598 182518, adI.ord x) = 33469587023211925805737 :=
  FacetGrid20.moment_fast (by decide) (by decide) [15800,26644,31402,36357,38018] (by decide +kernel) (by decide +kernel)

theorem nxA : nwc.mass (Tilt.tiles 144500 63000 15799 26644 31598 182518) 132167 (107354*178276) = 5760278343075090881996223330 :=
  nwS nxK nxL (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nxs : Tilt.aav 144500 63000 16668 25924 33337 182518 107354 = 22341423866892107847638 + bgQ.correction 144500 63000 25924 107354 := by
  have hg : nwM 144500 63000 16668 25924 33337 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16668 25924 33337 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=22341423866892107847638) (C:=632027780418489793596) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [5517] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nxM : Tilt.volume 144500 63000 16668 25924 33337 182518 132167 (107354*178276) = 5884856620411582999447558072 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [16669,25924,29663,37077,38018] (by decide +kernel) (by decide +kernel)

theorem nxN : (∑ x ∈ Tilt.tiles 144500 63000 16668 25924 33337 182518, adI.ord x) = 34366514308509563426133 :=
  FacetGrid20.moment_fast (by decide) (by decide) [16669,25924,29663,37077,38018] (by decide +kernel) (by decide +kernel)

theorem nxB : nwc.mass (Tilt.tiles 144500 63000 16668 25924 33337 182518) 132167 (107354*178276) = 5884925353440200018574410338 :=
  nwS nxM nxN (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nxt : Tilt.aav 144500 63000 16243 25924 32487 182518 107354 = 22086124183536190704537 + bgQ.correction 144500 63000 25924 107354 := by
  have hg : nwM 144500 63000 16243 25924 32487 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16243 25924 32487 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=22086124183536190704537) (C:=814330528429842878125) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [5092] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nxO : Tilt.volume 144500 63000 16243 25924 32487 182518 132167 (107354*178276) = 5817101554818842864547669852 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [16244,25924,30513,37077,38018] (by decide +kernel) (by decide +kernel)

theorem nxP : (∑ x ∈ Tilt.tiles 144500 63000 16243 25924 32487 182518, adI.ord x) = 33870519612460167110043 :=
  FacetGrid20.moment_fast (by decide) (by decide) [16244,25924,30513,37077,38018] (by decide +kernel) (by decide +kernel)

theorem nxC : nwc.mass (Tilt.tiles 144500 63000 16243 25924 32487 182518) 132167 (107354*178276) = 5817169295858067784881889938 :=
  nwS nxO nxP (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nxu : Tilt.aav 144500 63000 18199 25200 36398 182518 107354 = 22788402014479235658832 + bgQ.correction 144500 63000 25200 107354 := by
  have hg : nwM 144500 63000 18199 25200 36398 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 18199 25200 36398 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=22788402014479235658832) (C:=182938245040228176147) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [5600] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nxQ : Tilt.volume 144500 63000 18199 25200 36398 182518 132167 (107354*178276) = 6002208933409741133427638502 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [18200,25200,26602,37801,38018] (by decide +kernel) (by decide +kernel)

theorem nxR : (∑ x ∈ Tilt.tiles 144500 63000 18199 25200 36398 182518, adI.ord x) = 35223435142533051175785 :=
  FacetGrid20.moment_fast (by decide) (by decide) [18200,25200,26602,37801,38018] (by decide +kernel) (by decide +kernel)

theorem nxD : nwc.mass (Tilt.tiles 144500 63000 18199 25200 36398 182518) 132167 (107354*178276) = 6002279380280026199529990072 :=
  nwS nxQ nxR (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nxp : Tilt.aav 144500 63000 16668 25200 33337 182518 107354 = 22194582635066340160267 + bgQ.correction 144500 63000 25200 107354 := by
  have hg : nwM 144500 63000 16668 25200 33337 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16668 25200 33337 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=22194582635066340160267) (C:=610473611627960562387) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [4069] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nxG : Tilt.volume 144500 63000 16668 25200 33337 182518 132167 (107354*178276) = 5845530621836671655218848351 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [16669,25200,29663,37801,38018] (by decide +kernel) (by decide +kernel)

theorem nxH : (∑ x ∈ Tilt.tiles 144500 63000 16668 25200 33337 182518, adI.ord x) = 34063928213346046609131 :=
  FacetGrid20.moment_fast (by decide) (by decide) [16669,25200,29663,37801,38018] (by decide +kernel) (by decide +kernel)

theorem nxy : nwc.mass (Tilt.tiles 144500 63000 16668 25200 33337 182518) 132167 (107354*178276) = 5845598749693098347312066613 :=
  nwS nxG nxH (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem nws : Tilt.aav 144500 63000 14861 28771 29723 182518 107354 = 21126738734045875636192 + bgQ.correction 144500 63000 28771 107354 := by
  have hg : nwM 144500 63000 14861 28771 29723 24982 107354 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14861 28771 29723 107354 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := nwO (c:=21126738734045875636192) (C:=1771794054718745377719) hg hr (by decide) (by decide) (by decide)
    (FacetGrid20.packed_fast [9404] (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  rw [show 144500+63000-24982=182518 from rfl] at hbill
  exact hbill

theorem nwQ : Tilt.volume 144500 63000 14861 28771 29723 182518 132167 (107354*178276) = 5560979978124288887840473306 :=
  FacetGrid20.volume_fast (by decide) (by decide) (by decide) [14862,28771,33277,34230,38018] (by decide +kernel) (by decide +kernel)

theorem nwR : (∑ x ∈ Tilt.tiles 144500 63000 14861 28771 29723 182518, adI.ord x) = 32050707310246076460675 :=
  FacetGrid20.moment_fast (by decide) (by decide) [14862,28771,33277,34230,38018] (by decide +kernel) (by decide +kernel)

theorem nwF : nwc.mass (Tilt.tiles 144500 63000 14861 28771 29723 182518) 132167 (107354*178276) = 5561044079538909379993394656 :=
  nwS nwQ nwR (by decide +kernel)

end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwj
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def nwB:nwn:=base 14861 28771 29723 Dp
theorem nwp:aav 144500 63000 nwB 182518 107354=21126738734045875636192:=by
 have hc:107354+63000≤144500+28771+1:=by decide
 rw[nwB,nwo,nws,nwA hc,Nat.add_zero]
theorem nwK:nwc.mass (tiles 144500 63000 nwB 182518) 132167 (107354*178276)=5561044079538909379993394656:=by
 rw[nwB,nwy,nwF]
def nwC:nwn:=plus nwB 15335 28078 30671 Dp Dp Dp Dp
theorem nwq:aav 144500 63000 nwC 182518 107354=21604462369702451967948:=by
 exact nwx nwB nwC 15335 28078 30671 14861 29723
  Dp Dp Dp Dp rfl rfl rfl
  nwp nwt nwu Kq
theorem nwL:nwc.mass (tiles 144500 63000 nwC 182518) 132167 (107354*178276)=5688726329939234504841315779:=by
 exact nwz nwB nwC 15335 28078 30671 14861 29723
  Dp Dp Dp Dp rfl rfl rfl
  nwK nwG nwH Kq
def nwD:nwn:=plus nwC 15799 27365 31598 Dp Dp Dp Dp
theorem nwr:aav 144500 63000 nwD 182518 107354=22002130498390805588195:=by
 exact nwx nwC nwD 15799 27365 31598 15335 30671
  Dp Dp Dp Dp rfl rfl rfl
  nwq nwv nww Kq
theorem bhR:nwc.mass (tiles 144500 63000 nwD 182518) 132167 (107354*178276)=5794769022235616702246502058:=by
 exact nwz nwC nwD 15799 27365 31598 15335 30671
  Dp Dp Dp Dp rfl rfl rfl
  nwL nwI nwJ Kq
def nxv:nwn:=plus nwD 16243 26644 32487 Dp Dp Dp Dp
theorem nxm:aav 144500 63000 nxv 182518 107354=22323080108928966381997:=by
 exact nwx nwD nxv 16243 26644 32487 15799 31598
  Dp Dp Dp Dp rfl rfl rfl
  nwr nxq nxr Kq
theorem bhS:nwc.mass (tiles 144500 63000 nxv 182518) 132167 (107354*178276)=5880152073157008072166984942:=by
 exact nwz nwD nxv 16243 26644 32487 15799 31598
  Dp Dp Dp Dp rfl rfl rfl
  bhR nxz nxA Kq
def nxw:nwn:=plus nxv 16668 25924 33337 Dp Dp Dp Dp
theorem nxn:aav 144500 63000 nxw 182518 107354=22578379792284883525098:=by
 exact nwx nxv nxw 16668 25924 33337 16243 32487
  Dp Dp Dp Dp rfl rfl rfl
  nxm nxs nxt Kq
theorem nxE:nwc.mass (tiles 144500 63000 nxw 182518) 132167 (107354*178276)=5947908130739140305859505342:=by
 exact nwz nxv nxw 16668 25924 33337 16243 32487
  Dp Dp Dp Dp rfl rfl rfl
  bhS nxB nxC Kq
def nxx:nwn:=plus nxw 18199 25200 36398 Dp Dp Dp Dp
theorem nxo:aav 144500 63000 nxx 182518 107354=23172199171697779023663:=by
 exact nwx nxw nxx 18199 25200 36398 16668 33337
  Dp Dp Dp Dp rfl rfl rfl
  nxn nxu nxp Kq
theorem nxF:nwc.mass (tiles 144500 63000 nxx 182518) 132167 (107354*178276)=6104588761326068158077428801:=by
 exact nwz nxw nxx 18199 25200 36398 16668 33337
  Dp Dp Dp Dp rfl rfl rfl
  nxE nxD nxy Kq
def nwE:=tiles 144500 63000 nxx 182518
theorem valid:nwc.Limits nwE 144500 63000 132167:=
 aEO Dp Dp
theorem covers[Fintype ι][CharP k 2130706433](pin msg:ι→k)(hi:Fintype.card ι=262144):
  30135781660525573698315329≤finrank k (nwc.source nwE 132167 63000 (107354*178276) (nwc.permits pin msg 107354)):=
 bound pin msg hi Dp Dp Dp nxo nxF Kq
end aaa.adH.Tilt.nwk.nwj
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwi
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nwu:Tilt.aav 7619 3284 798 1406 1597 9602 5654=8519640335813582+bgQ.correction 7619 3284 1406 5654:=by
 have hg:nwM 7619 3284 798 1406 1597 1301 5654:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 798 1406 1597 5654:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=8519640335813582) (C:=540708256992470) hg hr Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1301=9602 from rfl] at hbill
 exact hbill
theorem nwV:Tilt.volume 7619 3284 798 1406 1597 9602 132167 (5654*178276)=2242654995414416642290:=
 nwP Dp Dp Dp Kq
theorem nwW:(∑x∈Tilt.tiles 7619 3284 798 1406 1597 9602,adI.ord x)=12834826135066008:=
 nwN Dp Dp Kq
theorem nwH:nwc.mass (Tilt.tiles 7619 3284 798 1406 1597 9602) 132167 (5654*178276)=2242680665066686774306:=
 nwS nwV nwW Kq
end aaa.adH.Tilt.nwk.nwi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwi
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nwv:Tilt.aav 7619 3284 945 1313 1890 9602 5654=9020666182589887+bgQ.correction 7619 3284 1313 5654:=by
 have hg:nwM 7619 3284 945 1313 1890 1301 5654:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 945 1313 1890 5654:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=9020666182589887) (C:=77726813680884) hg hr Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1301=9602 from rfl] at hbill
 exact hbill
theorem nwX:Tilt.volume 7619 3284 945 1313 1890 9602 132167 (5654*178276)=2375262718384090563735:=
 nwP Dp Dp Dp Kq
theorem nwY:(∑x∈Tilt.tiles 7619 3284 945 1313 1890 9602,adI.ord x)=13782610505097191:=
 nwN Dp Dp Kq
theorem nwI:nwc.mass (Tilt.tiles 7619 3284 945 1313 1890 9602) 132167 (5654*178276)=2375290283605100758117:=
 nwS nwX nwY Kq
end aaa.adH.Tilt.nwk.nwi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwi
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nww:Tilt.aav 7619 3284 853 1313 1706 9602 5654=8725031997209658+bgQ.correction 7619 3284 1313 5654:=by
 have hg:nwM 7619 3284 853 1313 1706 1301 5654:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 853 1313 1706 5654:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=8725031997209658) (C:=289393010113801) hg hr Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1301=9602 from rfl] at hbill
 exact hbill
theorem nwZ:Tilt.volume 7619 3284 853 1313 1706 9602 132167 (5654*178276)=2297196765928648102141:=
 nwP Dp Dp Dp Kq
theorem nw0:(∑x∈Tilt.tiles 7619 3284 853 1313 1706 9602,adI.ord x)=13212994167904846:=
 nwN Dp Dp Kq
theorem nwJ:nwc.mass (Tilt.tiles 7619 3284 853 1313 1706 9602) 132167 (5654*178276)=2297223191916983911833:=
 nwS nwZ nw0 Kq
end aaa.adH.Tilt.nwk.nwi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwi
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nws:Tilt.aav 7619 3284 798 1489 1597 9602 5654=8555754660378281+bgQ.correction 7619 3284 1489 5654:=by
 have hg:nwM 7619 3284 798 1489 1597 1301 5654:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 798 1489 1597 5654:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=8555754660378281) (C:=563482565687342) hg hr Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1301=9602 from rfl] at hbill
 exact hbill
theorem nwQ:Tilt.volume 7619 3284 798 1489 1597 9602 132167 (5654*178276)=2252208277423436431862:=
 nwP Dp Dp Dp Kq
theorem nwR:(∑x∈Tilt.tiles 7619 3284 798 1489 1597 9602,adI.ord x)=12909579705957864:=
 nwN Dp Dp Kq
theorem nwF:nwc.mass (Tilt.tiles 7619 3284 798 1489 1597 9602) 132167 (5654*178276)=2252234096582848347590:=
 nwS nwQ nwR Kq
end aaa.adH.Tilt.nwk.nwi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwi
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nwt:Tilt.aav 7619 3284 853 1406 1706 9602 5654=8840942513346002+bgQ.correction 7619 3284 1406 5654:=by
 have hg:nwM 7619 3284 853 1406 1706 1301 5654:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 853 1406 1706 5654:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=8840942513346002) (C:=311392657970174) hg hr Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1301=9602 from rfl] at hbill
 exact hbill
theorem nwT:Tilt.volume 7619 3284 853 1406 1706 9602 132167 (5654*178276)=2328153901724184193996:=
 nwP Dp Dp Dp Kq
theorem nwU:(∑x∈Tilt.tiles 7619 3284 853 1406 1706 9602,adI.ord x)=13449906961587859:=
 nwN Dp Dp Kq
theorem nwG:nwc.mass (Tilt.tiles 7619 3284 853 1406 1706 9602) 132167 (5654*178276)=2328180801538107369714:=
 nwS nwT nwU Kq
end aaa.adH.Tilt.nwk.nwi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nwi
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def nwB:nwn:=base 798 1489 1597 Dp
theorem nwp:aav 7619 3284 nwB 9602 5654=8555754660378281:=by
 have hc:5654+3284≤7619+1489+1:=by decide
 rw[nwB,nwo,nws,nwA hc,Nat.add_zero]
theorem nwK:nwc.mass (tiles 7619 3284 nwB 9602) 132167 (5654*178276)=2252234096582848347590:=by
 rw[nwB,nwy,nwF]
def nwC:nwn:=plus nwB 853 1406 1706 Dp Dp Dp Dp
theorem nwq:aav 7619 3284 nwC 9602 5654=8877056837910701:=by
 exact nwx nwB nwC 853 1406 1706 798 1597
  Dp Dp Dp Dp rfl rfl rfl
  nwp nwt nwu Kq
theorem nwL:nwc.mass (tiles 7619 3284 nwC 9602) 132167 (5654*178276)=2337734233054268942998:=by
 exact nwz nwB nwC 853 1406 1706 798 1597
  Dp Dp Dp Dp rfl rfl rfl
  nwK nwG nwH Kq
def nwD:nwn:=plus nwC 945 1313 1890 Dp Dp Dp Dp
theorem nwr:aav 7619 3284 nwD 9602 5654=9172691023290930:=by
 exact nwx nwC nwD 945 1313 1890 853 1706
  Dp Dp Dp Dp rfl rfl rfl
  nwq nwv nww Kq
theorem bhR:nwc.mass (tiles 7619 3284 nwD 9602) 132167 (5654*178276)=2415801324742385789282:=by
 exact nwz nwC nwD 945 1313 1890 853 1706
  Dp Dp Dp Dp rfl rfl rfl
  nwL nwI nwJ Kq
def nwE:=tiles 7619 3284 nwD 9602
theorem valid:nwc.Limits nwE 7619 3284 132167:=
 aEO Dp Dp
theorem covers[Fintype ι][CharP k 2130706433](pin msg:ι→k)(hi:Fintype.card ι=262144):
  11235409132808235362≤finrank k (nwc.source nwE 132167 3284 (5654*178276) (nwc.permits pin msg 5654)):=
 bound pin msg hi Dp Dp Dp nwr bhR Kq
end aaa.adH.Tilt.nwk.nwi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Entry
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol
open aaa.adH.Tilt.nwk
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP k 2130706433]
theorem aeW(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤132167):
  nwc.Aligned (aSW ρ) (word ρ fam) fam.aaR (ajD E ρ fam) 132167 46109:=by
 refine⟨aTl ρ,?_⟩
 intro z hz
 obtain⟨s,hs,hc⟩:=fam.aTi hz
 refine⟨(fam.g z).map ρ,s,rfl,(Polynomial.natDegree_map_le ..).trans (hdeg hz),hc,?_⟩
 intro i hi
 rw[aSW,Polynomial.eval_map_apply,fam.am3.mp (hs hi)]
 rfl
def f2X(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤132167):
  aCO fam.aaR (ajD E ρ fam) 144500 63000 144500 (fun _ _=>True) aES:=by
 have hne:fam.aaR.Nonempty:=by
  obtain⟨z,hz,_⟩:=fam.pair
  exact⟨z,hz⟩
 exact nwc.nwl nwj.valid (aeW ρ fam hdeg) hne
  (nwj.covers (aSW ρ) (word ρ fam) IRSProfile.card_index) (by norm_num[aES])
def f2Z(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤132167):
  aCO fam.aaR (ajD E ρ fam) 7619 3284 7619
   (aEs k fam.aaR (ajD E ρ fam) 7619) aFf:=by
 have hne:fam.aaR.Nonempty:=by
  obtain⟨z,hz,_⟩:=fam.pair
  exact⟨z,hz⟩
 exact nwc.nwm nwi.valid (aeW ρ fam hdeg) hne
  (nwi.covers (aSW ρ) (word ρ fam) IRSProfile.card_index)
  (by decide) (by decide) (by norm_num[aFf])
end aaa.adI.Entry
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nyd
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nwt:Tilt.aav 540 235 66 95 133 681 401=17319603657+bgQ.correction 540 235 95 401:=by
 have hg:nwM 540 235 66 95 133 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 66 95 133 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=17319603657) (C:=190780141) hg hr Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem nwT:Tilt.volume 540 235 66 95 133 681 132167 (401*178276)=4548093851872032:=
 nwP Dp Dp Dp Kq
theorem nwU:(∑x∈Tilt.tiles 540 235 66 95 133 681,adI.ord x)=26554785835:=
 nwN Dp Dp Kq
theorem nwG:nwc.mass (Tilt.tiles 540 235 66 95 133 681) 132167 (401*178276)=4548146961443702:=
 nwS nwT nwU Kq
end aaa.adH.Tilt.nwk.nyd
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nyd
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nwu:Tilt.aav 540 235 58 95 117 681 401=16473294263+bgQ.correction 540 235 95 401:=by
 have hg:nwM 540 235 58 95 117 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 58 95 117 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=16473294263) (C:=778020653) hg hr Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem nwV:Tilt.volume 540 235 58 95 117 681 132167 (401*178276)=4324320733266786:=
 nwP Dp Dp Dp Kq
theorem nwW:(∑x∈Tilt.tiles 540 235 58 95 117 681,adI.ord x)=24915613577:=
 nwN Dp Dp Kq
theorem nwH:nwc.mass (Tilt.tiles 540 235 58 95 117 681) 132167 (401*178276)=4324370564493940:=
 nwS nwV nwW Kq
end aaa.adH.Tilt.nwk.nyd
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nyd
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem nws:Tilt.aav 540 235 58 105 117 681 401=16692022410+bgQ.correction 540 235 105 401:=by
 have hg:nwM 540 235 58 105 117 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 58 105 117 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=nwO (c:=16692022410) (C:=858318490) hg hr Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem nwQ:Tilt.volume 540 235 58 105 117 681 132167 (401*178276)=4382444872751246:=
 nwP Dp Dp Dp Kq
theorem nwR:(∑x∈Tilt.tiles 540 235 58 105 117 681,adI.ord x)=25368970366:=
 nwN Dp Dp Kq
theorem nwF:nwc.mass (Tilt.tiles 540 235 58 105 117 681) 132167 (401*178276)=4382495610691978:=
 nwS nwQ nwR Kq
end aaa.adH.Tilt.nwk.nyd
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adH.Tilt.nwk.nyd
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def nwB:nwn:=base 58 105 117 Dp
theorem nwp:aav 540 235 nwB 681 401=16692022410:=by
 have hc:401+235≤540+105+1:=by decide
 rw[nwB,nwo,nws,nwA hc,Nat.add_zero]
theorem nwK:nwc.mass (tiles 540 235 nwB 681) 132167 (401*178276)=4382495610691978:=by
 rw[nwB,nwy,nwF]
def nwC:nwn:=plus nwB 66 95 133 Dp Dp Dp Dp
theorem nwq:aav 540 235 nwC 681 401=17538331804:=by
 exact nwx nwB nwC 66 95 133 58 117
  Dp Dp Dp Dp rfl rfl rfl
  nwp nwt nwu (by decide+kernel)
theorem nwL:nwc.mass (tiles 540 235 nwC 681) 132167 (401*178276)=4606272007641740:=by
 exact nwz nwB nwC 66 95 133 58 117
  Dp Dp Dp Dp rfl rfl rfl
  nwK nwG nwH (by decide+kernel)
def nwE:=tiles 540 235 nwC 681
theorem valid:nwc.Limits nwE 540 235 132167:=
 aEO Dp Dp
theorem covers[Fintype ι][CharP k 2130706433](pin msg:ι→k)(hi:Fintype.card ι=262144):
  8703555213964≤finrank k (nwc.source nwE 132167 235 (401*178276) (nwc.permits pin msg 401)):=
 bound pin msg hi Dp Dp Dp nwq nwL (by decide+kernel)
end aaa.adH.Tilt.nwk.nyd
end
end
section
set_option backward.isDefEq.respectTransparency false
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
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def f3C(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧abo Fin.val 235 F∧aeU k F∧ ∀x∈T,F∈afE (y x) j
def dPO(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧abo Fin.val 235 F∧aeU k F∧ ∀x∈T,eval (y x) F=0
theorem f3C.lower(h:f3C k T y a (j+1) F):f3C k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>al0 _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem f3C.diff(h:f3C k T y a (j+1) F):f3C k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),aFg h.2.2.1,fun x hx=>aBG 3 (h.2.2.2 x hx)⟩
 exact acP (((abo.acJ h.1).pd _).mono (Nat.sub_le ..))
theorem f3C.extract(h:f3C k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  dPO k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←afF]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (aEA hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem aCO.nyh(h:aCO T y a w a (f3C k T y a) σ)
  (hp:aB4 D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(aDE a w b u r t z a:ℚ)<σ):
  dPO k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
end aaa.aeP
end
noncomputable section
namespace aaa.adI.Entry
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
open aaa.adH.Tilt.nwk
variable[CharP k 2130706433]
def f3D:ℚ:=8644116242878/46108
def f3E(ρ:K →+* k)(fam:Family)
  (hi:nwc.Aligned (aSW ρ) (word ρ fam) fam.aaR (ajD E ρ fam) 132167 46109):
  aCO fam.aaR (ajD E ρ fam) 540 235 540
   (f3C k fam.aaR (ajD E ρ fam) 540) f3D where
 aDZ:=nwc.sections E nyd.nwE (aSW ρ) (word ρ fam) 132167 46109 235 401
 proper:=fun j _=>nwc.proper nyd.valid hi 401 j
 rows:=by
  intro j _
  apply Submodule.span_mono
  rintro _ ⟨F,⟨hf,ha⟩,rfl⟩
  refine⟨(aCi.mp (nwc.nyf (E:=E) nyd.valid hf)).1,
   Finset.sup_le_iff.mp (aCi.mp (nwc.nyf (E:=E) nyd.valid hf)).2,
   nwc.nyi nyd.valid hf (by decide) (by unfold nwc.budget;omega),?_⟩
  intro t ht
  obtain⟨P,s,hj,hp,hz,hh⟩:=hi.2 t ht
  rw[hj]
  exact nwc.nye nyd.valid hi.1 hp hz hh hf ha
 lower:=by
  obtain⟨z,hz,_⟩:=fam.pair
  exact nwc.nyg nyd.valid hi ⟨z,hz⟩
   (nyd.covers (aSW ρ) (word ρ fam) IRSProfile.card_index)
   (by norm_num[f3D])
end aaa.adI.Entry
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Entry
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Protocol ProximityPrize.Benchmark
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][CharP k 2130706433]
def f3F(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤132167):
  aCO fam.aaR (ajD E ρ fam) 540 235 540
   (f3C k fam.aaR (ajD E ρ fam) 540) f3D:=
 f3E ρ fam (aeW ρ fam hdeg)
end aaa.adI.Entry
end
end
end
