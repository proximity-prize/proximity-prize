import ProximityPrize.SubmissionBinaryLower.ExteriorRank63
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Offset63
open Polynomial B6444Field B6407SeedResidue B6445Zero
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => (linear η high6)
local notation "Lo" => (linear η low6)
attribute [local irreducible] linear
private theorem digit53 {x y u v n:ℕ} (a:u<n) (b:v<n)
  (eq:x*n+u=y*n+v):x=y∧u=v:=by
 have e:x=y:=by
  rcases lt_trichotomy x y with l|e|g
  ·have h:=Nat.mul_le_mul_right n (show x+1≤y by omega)
   rw[Nat.add_mul,one_mul] at h
   omega
  ·exact e
  have h:=Nat.mul_le_mul_right n (show y+1≤x by omega)
  rw[Nat.add_mul,one_mul] at h
  omega
 rw[e] at eq
 exact ⟨e,by omega⟩
private theorem permute63 {m n k T a D:ℕ} (div:D*(k+1)=8192) (bound:n<D)
  (offset:T=a*(k+1)) (cop:Nat.Coprime D a):
  Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (0+1) × Fin (k+1) =>
   z.1.val*8192+z.2.1.val*T+z.2.2.1.val*0+z.2.2.2.val):=by
 rintro ⟨i,j,u,x⟩ ⟨i',j',u',x'⟩ eq
 dsimp only at eq
 simp only[Nat.mul_zero,Nat.add_zero,←div,offset,←Nat.mul_assoc,←Nat.add_mul] at eq
 obtain ⟨e,ex⟩:=digit53 x.isLt x'.isLt eq
 have h:Nat.ModEq D (i.val*D+j.val*a) (i'.val*D+j'.val*a):=by rw[e]
 rw[Nat.mul_modulus_add_modEq_iff,Nat.modEq_mul_modulus_add_iff] at h
 have je:=(Nat.ModEq.cancel_right_of_coprime cop h).eq_of_lt_of_lt (by omega) (by omega)
 rw[je] at e
 have ie:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel e)
 ext<;>dsimp only<;>omega

private theorem boxes {R:Finset F} (f:Split60 S η p) (joint:Joint S R)
    (need:2090+S.U.natDegree<3*R.card)
    (top:p.natDegree=S.e.natDegree+32) (cap:p.natDegree≤60)
    (g:ℕ) (lo:0<g) (hi:g<32) (ne:g≠16)
    (w:Axis S 1 256 p.natDegree (256*S.e.natDegree) (256*g)):False:=by
  have h:=f.top
  have du:S.U.natDegree=256*S.e.natDegree+8192:=by omega
  have u:Axis S 0 256 0 (256*S.e.natDegree) 8192:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases bit32:g%2=1
  · have odd:∀ x:Fin 32,x.val%2=1 → Nat.Coprime 32 x.val:=by decide
    have cop:Nat.Coprime 32 (g/1):=odd ⟨g/1,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w (flat S) 38 8 0 255 122
      ((38*S.U.natDegree+8*(256*S.e.natDegree+256*g)+255)/122)
      (by decide) (by rw[f.len];decide)
      (permute63 (D:=32) (a:=g/1) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  by_cases bit16:g%4=2
  · have odd:∀ x:Fin 16,x.val%2=1 → Nat.Coprime 16 x.val:=by decide
    have cop:Nat.Coprime 16 (g/2):=odd ⟨g/2,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w (flat S) 9 6 0 511 41
      ((9*S.U.natDegree+6*(256*S.e.natDegree+256*g)+511)/41)
      (by decide) (by rw[f.len];decide)
      (permute63 (D:=16) (a:=g/2) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  by_cases bit8:g%8=4
  · have odd:∀ x:Fin 8,x.val%2=1 → Nat.Coprime 8 x.val:=by decide
    have cop:Nat.Coprime 8 (g/4):=odd ⟨g/4,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w (flat S) 5 4 0 1023 24
      ((5*S.U.natDegree+4*(256*S.e.natDegree+256*g)+1023)/24)
      (by decide) (by rw[f.len];decide)
      (permute63 (D:=8) (a:=g/4) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  by_cases bit4:g%16=8
  · have odd:∀ x:Fin 4,x.val%2=1 → Nat.Coprime 4 x.val:=by decide
    have cop:Nat.Coprime 4 (g/8):=odd ⟨g/8,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w (flat S) 5 3 0 2047 22
      ((5*S.U.natDegree+3*(256*S.e.natDegree+256*g)+2047)/22)
      (by decide) (by rw[f.len];decide)
      (permute63 (D:=4) (a:=g/8) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut joint
    omega
  omega

private theorem cancel {e p Q:F[X]} (en:e≠0) (top:p.natDegree=e.natDegree+32)
    (dq:Q.natDegree=32):
    ∃ c:F,(p-C c*(e*Q)).natDegree<p.natDegree:=by
  have qn:Q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
  have dn:(e*Q).natDegree=p.natDegree:=by rw[natDegree_mul en qn,dq,top]
  let c:=p.leadingCoeff/(e*Q).leadingCoeff
  have nc:(e*Q).leadingCoeff≠0:=leadingCoeff_ne_zero.mpr (mul_ne_zero en qn)
  have eq:(p-C c*(e*Q)).coeff p.natDegree=0:=by
    have h:(e*Q).coeff p.natDegree=(e*Q).leadingCoeff:=by rw[←dn];rfl
    rw[coeff_sub,coeff_C_mul,h]
    exact sub_eq_zero.mpr (div_mul_cancel₀ p.leadingCoeff nc).symm
  have le:(C c*(e*Q)).natDegree≤p.natDegree:=(natDegree_C_mul_le _ _).trans dn.le
  have d:=natDegree_sub_le p (C c*(e*Q))
  refine ⟨c,?_⟩
  by_contra! ge
  have same:p.natDegree=(p-C c*(e*Q)).natDegree:=by omega
  have zero:p-C c*(e*Q)=0:=by
    rw[same] at eq
    exact leadingCoeff_eq_zero.mp eq
  rw[zero,natDegree_zero] at ge
  omega

def Align (η:BF64 →+* F) (e p:F[X]):Prop:=
 p.natDegree=e.natDegree+32 → ∃ c:F,
   let a:=p-C c*(e*linear η Narrow61.top61)
   a.natDegree=e.natDegree+16

theorem align [IsAlgClosed F] (f:Split60 S η p) {R:Finset F} (joint:Joint S R)
    (need:2090+S.U.natDegree<3*R.card) (cap:p.natDegree≤60)
    (dep:¬Shift63.Independent S.e (S.e*Hi+p) Lo):Align η S.e p:=by
  intro top
  have dq:(linear η Narrow61.top61).natDegree=32:=
    linear_degree η Narrow61.top61 5 (by decide) (by decide +kernel)
  obtain ⟨c,drop⟩:=cancel f.en top dq
  refine ⟨c,?_⟩
  let a:=p-C c*(S.e*linear η Narrow61.top61)
  change a.natDegree<p.natDegree at drop
  change a.natDegree=S.e.natDegree+16
  let E:=S.e^256
  let B:=Lo+C (c^256)*linear η Narrow61.base61
  let H:=S.U+C (c^256)*(Hi*E)
  have id:H=B*E+a^256:=by
    have sq:a^256=p^256+(C c*(S.e*linear η Narrow61.top61))^256:=by
      unfold a
      rw[CharTwo.sub_eq_add,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2 8]
    unfold H B E
    rw[f.eu,f.len,Narrow61.split61,sq,mul_pow,mul_pow,map_pow]
    ring
  have den:E.natDegree=256*S.e.natDegree:=natDegree_pow _ _
  have db:B.natDegree≤128:=by
    have l:(Lo).natDegree≤128:=linear_degree_le η low6 7 (by decide)
    have b:(linear η Narrow61.base61).natDegree≤128:=linear_degree_le η Narrow61.base61 7 (by decide)
    exact (natDegree_add_le _ _).trans (max_le l ((natDegree_C_mul_le _ _).trans b))
  have bound:(B*E).natDegree≤128+256*S.e.natDegree:=
    natDegree_mul_le.trans (Nat.add_le_add db den.le)
  have du:S.U.natDegree=256*S.e.natDegree+8192:=by have ht:=f.top;omega
  have low:¬a.natDegree≤S.e.natDegree:=fun l=>dep (Rank63.proper η f.en c l)
  by_contra mid
  let v:=a.natDegree-S.e.natDegree
  have dh:H.natDegree=256*S.e.natDegree+256*v:=by
    rw[id,natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow]
    unfold v
    omega
  have hn:H≠0:=by intro z;rw[z,natDegree_zero] at dh;unfold v at dh;omega
  have dHi:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  obtain ⟨h0,h1⟩:=f.hiAxis61 dHi (by decide) p.natDegree (by omega)
  obtain ⟨_,_,pu,pe⟩:=f.pack (le_refl _)
  rw[f.len] at pu pe
  have base:Packed S 1 256 p.natDegree E:=by simpa using h0.mul pe
  have packed:Packed S 1 256 p.natDegree H:=by
    have hu : Packed S 1 256 p.natDegree S.U := by
      simpa only [one_mul, Nat.add_zero, Nat.zero_add] using h0.mul pu
    have he : Packed S 1 256 p.natDegree (Hi*E) := by
      simpa only [Nat.add_zero, Nat.zero_add] using h1.mul pe
    exact hu.add (he.scale (c^256))
  have w:Axis S 1 256 p.natDegree (256*S.e.natDegree) (256*v):=
    ⟨⟨E,pow_ne_zero _ f.en,den,base⟩,⟨H,hn,dh,packed⟩⟩
  exact (boxes η f joint need top cap v (by unfold v;omega) (by unfold v;omega)
    (by unfold v;omega) w)

private theorem permute16 {m n k T a D:ℕ} (div:D*(k+1)=4096) (bound:n<D)
  (offset:T=a*(k+1)) (cop:Nat.Coprime D a):
  Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (0+1) × Fin (k+1) =>
   z.1.val*4096+z.2.1.val*T+z.2.2.1.val*0+z.2.2.2.val):=by
 rintro ⟨i,j,u,x⟩ ⟨i',j',u',x'⟩ eq
 dsimp only at eq
 simp only[Nat.mul_zero,Nat.add_zero,←div,offset,←Nat.mul_assoc,←Nat.add_mul] at eq
 obtain ⟨e,ex⟩:=digit53 x.isLt x'.isLt eq
 have h:Nat.ModEq D (i.val*D+j.val*a) (i'.val*D+j'.val*a):=by rw[e]
 rw[Nat.mul_modulus_add_modEq_iff,Nat.modEq_mul_modulus_add_iff] at h
 have je:=(Nat.ModEq.cancel_right_of_coprime cop h).eq_of_lt_of_lt (by omega) (by omega)
 rw[je] at e
 have ie:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel e)
 ext<;>dsimp only<;>omega
private theorem orders {m n l k T a D:ℕ} (sl:l≤1) (div:D*(k+1)=4096) (bound:n<D)
  (offset:T=a*(k+1)) (cop:Nat.Coprime D a):
  Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1) =>
   z.1.val*8192+z.2.1.val*T+z.2.2.1.val*4096+z.2.2.2.val):=by
 rintro ⟨i,j,u,x⟩ ⟨i',j',u',x'⟩ eq
 dsimp only at eq
 have eq':(i.val*2+u.val)*4096+j.val*T+x.val=(i'.val*2+u'.val)*4096+j'.val*T+x'.val:=by
   calc
    _ = i.val*8192+j.val*T+u.val*4096+x.val := by ring
    _ = i'.val*8192+j'.val*T+u'.val*4096+x'.val := eq
    _ = _ := by ring
 simp only[←div,offset,←Nat.mul_assoc,←Nat.add_mul] at eq'
 obtain ⟨e,ex⟩:=digit53 x.isLt x'.isLt eq'
 have h:Nat.ModEq D ((i.val*2+u.val)*D+j.val*a) ((i'.val*2+u'.val)*D+j'.val*a):=by rw[e]
 rw[Nat.mul_modulus_add_modEq_iff,Nat.modEq_mul_modulus_add_iff] at h
 have je:=(Nat.ModEq.cancel_right_of_coprime cop h).eq_of_lt_of_lt (by omega) (by omega)
 rw[je] at e
 have ie:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel e)
 ext<;>dsimp only<;>omega

private theorem price16 (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
    (top:p.natDegree=S.e.natDegree+16) (cap:p.natDegree≤51)
    (need:2090+S.U.natDegree<3*R.card)
    (j:ℕ) (lo:2≤j) (hi:j<32) (skip:j%8≠0)
    (w:Axis S 1 512 (1*p.natDegree) (512*S.e.natDegree) (256*j)):False:=by
  have ht:=f.top
  have du:S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have u:Axis S 0 256 0 (256*S.e.natDegree) 4096:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases bit16:j%2=1
  · have odd:∀ x:Fin 32,x.val%2=1 → Nat.Coprime 16 x.val:=by decide
    have cop:Nat.Coprime 16 (j/1):=odd ⟨j/1,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w (flat S) 44 7 0 255 150
      ((44*S.U.natDegree+7*(512*S.e.natDegree+256*j)+0*(256*S.e.natDegree+4096)+255)/150)
      (by decide) (by rw[f.len];decide)
      (permute16 (D:=16) (a:=j/1) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  by_cases bit8:j%4=2
  · have odd:∀ x:Fin 32,x.val%2=1 → Nat.Coprime 8 x.val:=by decide
    have cop:Nat.Coprime 8 (j/2):=odd ⟨j/2,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w (flat S) 16 5 0 511 68
      ((16*S.U.natDegree+5*(512*S.e.natDegree+256*j)+0*(256*S.e.natDegree+4096)+511)/68)
      (by decide) (by rw[f.len];decide)
      (permute16 (D:=8) (a:=j/2) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  by_cases bit4:j%8=4
  · have odd:∀ x:Fin 32,x.val%2=1 → Nat.Coprime 4 x.val:=by decide
    have cop:Nat.Coprime 4 (j/4):=odd ⟨j/4,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w (flat S) 14 3 0 1023 52
      ((14*S.U.natDegree+3*(512*S.e.natDegree+256*j)+0*(256*S.e.natDegree+4096)+1023)/52)
      (by decide) (by rw[f.len];decide)
      (permute16 (D:=4) (a:=j/4) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  omega

private theorem price32 (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
    (top:p.natDegree=S.e.natDegree+32) (cap:p.natDegree≤60)
    (need:2090+S.U.natDegree<3*R.card)
    (v:Axis S 1 256 p.natDegree (256*S.e.natDegree) 4096)
    (j:ℕ) (lo:2≤j) (hi:j<32) (skip:j%8≠0)
    (w:Axis S 2 512 (2*p.natDegree) (512*S.e.natDegree) (256*j)):False:=by
  have ht:=f.top
  have du:S.U.natDegree=256*S.e.natDegree+8192:=by omega
  have u:Axis S 0 256 0 (256*S.e.natDegree) 8192:=
    (f.axes (c:=S.e.natDegree+max S.e.natDegree p.natDegree) rfl du (le_refl _)).2
  by_cases bit16:j%2=1
  · have odd:∀ x:Fin 32,x.val%2=1 → Nat.Coprime 16 x.val:=by decide
    have cop:Nat.Coprime 16 (j/1):=odd ⟨j/1,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w v 26 4 1 255 86
      ((26*S.U.natDegree+4*(512*S.e.natDegree+256*j)+1*(256*S.e.natDegree+4096)+255)/86)
      (by decide) (by rw[f.len];decide)
      (orders (D:=16) (a:=j/1) (by decide) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  by_cases bit8:j%4=2
  · have odd:∀ x:Fin 32,x.val%2=1 → Nat.Coprime 8 x.val:=by decide
    have cop:Nat.Coprime 8 (j/2):=odd ⟨j/2,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w v 6 2 1 511 26
      ((6*S.U.natDegree+2*(512*S.e.natDegree+256*j)+1*(256*S.e.natDegree+4096)+511)/26)
      (by decide) (by rw[f.len];decide)
      (orders (D:=8) (a:=j/2) (by decide) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  by_cases bit4:j%8=4
  · have odd:∀ x:Fin 32,x.val%2=1 → Nat.Coprime 4 x.val:=by decide
    have cop:Nat.Coprime 4 (j/4):=odd ⟨j/4,by omega⟩ (by dsimp only;omega)
    have cut:=grid u w v 4 1 1 1023 17
      ((4*S.U.natDegree+1*(512*S.e.natDegree+256*j)+1*(256*S.e.natDegree+4096)+1023)/17)
      (by decide) (by rw[f.len];decide)
      (orders (D:=4) (a:=j/4) (by decide) (by decide) (by decide) (by omega) cop) (by omega) (by omega)
    have cr:=cut_card cut rt
    omega
  omega

private theorem cancel16 {e p Q:F[X]} (en:e≠0) (top:p.natDegree=e.natDegree+(e.natDegree+16))
    (dq:Q.natDegree=e.natDegree+16):
    ∃ c:F,(p-C c*(e*Q)).natDegree<p.natDegree:=by
  have qn:Q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
  have dn:(e*Q).natDegree=p.natDegree:=by rw[natDegree_mul en qn,dq,top]
  let c:=p.leadingCoeff/(e*Q).leadingCoeff
  have nc:(e*Q).leadingCoeff≠0:=leadingCoeff_ne_zero.mpr (mul_ne_zero en qn)
  have eq:(p-C c*(e*Q)).coeff p.natDegree=0:=by
    have h:(e*Q).coeff p.natDegree=(e*Q).leadingCoeff:=by rw[←dn];rfl
    rw[coeff_sub,coeff_C_mul,h]
    exact sub_eq_zero.mpr (div_mul_cancel₀ p.leadingCoeff nc).symm
  have le:(C c*(e*Q)).natDegree≤p.natDegree:=(natDegree_C_mul_le _ _).trans dn.le
  have d:=natDegree_sub_le p (C c*(e*Q))
  refine ⟨c,?_⟩
  by_contra! ge
  have same:p.natDegree=(p-C c*(e*Q)).natDegree:=by omega
  have zero:p-C c*(e*Q)=0:=by
    rw[same] at eq
    exact leadingCoeff_eq_zero.mp eq
  rw[zero,natDegree_zero] at ge
  omega


def Second (η:BF64 →+* F) (e q:F[X]):Prop:=
  ∃ a b:F,let r:=q^2-C a*(e^2*linear η Narrow61.top61)-C b*(e*q)
  r.natDegree≤2*e.natDegree+1 ∨ r.natDegree=2*e.natDegree+8 ∨ r.natDegree=2*e.natDegree+24

private theorem reduceTwice {q B W:F[X]} {i j:ℕ}
    (f:Split60 S η p) (cc:S.e.natDegree≤p.natDegree)
    (dq:q.natDegree=S.e.natDegree+16) (db:B.natDegree≤128)
    (id:W=B*S.e^256+q^256)
    (pe:Packed S i 256 j (S.e^256)) (pw:Packed S i 256 j W)
    (pw':Packed S 1 256 p.natDegree W)
    (price:∀ v:ℕ,2≤v → v<32 → v%8≠0 →
      Axis S (i+1) 512 (j+p.natDegree) (512*S.e.natDegree) (256*v) → False):
    Second η S.e q:=by
  have dt:(linear η Narrow61.top61).natDegree=32:=
    linear_degree η Narrow61.top61 5 (by decide) (by decide +kernel)
  have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
  have pre:(q^2).natDegree=(S.e^2).natDegree+32:=by rw[natDegree_pow,natDegree_pow];omega
  obtain ⟨a,da⟩:=cancel (pow_ne_zero 2 f.en) pre dt
  let y:=q^2-C a*(S.e^2*linear η Narrow61.top61)
  change y.natDegree<(q^2).natDegree at da
  rw[natDegree_pow] at da
  obtain ⟨b,small,mid⟩:∃ b:F,(y-C b*(S.e*q)).natDegree<2*S.e.natDegree+32 ∧
      (y-C b*(S.e*q)).natDegree≠2*S.e.natDegree+16:=by
    by_cases m:y.natDegree=2*S.e.natDegree+16
    · obtain ⟨b,d⟩:=cancel16 (e:=S.e) (Q:=q) (p:=y) f.en (by omega) dq
      exact ⟨b,by omega,by omega⟩
    exact ⟨0,by rw[map_zero,zero_mul,sub_zero];omega,by rw[map_zero,zero_mul,sub_zero];exact m⟩
  let z:=y-C b*(S.e*q)
  change z.natDegree<2*S.e.natDegree+32 at small
  change z.natDegree≠2*S.e.natDegree+16 at mid
  refine ⟨a,b,?_⟩
  change z.natDegree≤2*S.e.natDegree+1 ∨ z.natDegree=2*S.e.natDegree+8 ∨ z.natDegree=2*S.e.natDegree+24
  by_contra! high
  let E:=S.e^256
  let C₀:=B^2+C (b^256)*B+C (a^256)*linear η Narrow61.base61
  let P:=W*W+C (b^256)*(W*E)+C (a^256)*(E*(Hi*E))
  have eq:P=C₀*(E*E)+z^256:=by
    have exp:z^256=(q^2)^256+(C a*(S.e^2*linear η Narrow61.top61))^256+(C b*(S.e*q))^256:=by
      unfold z y
      simp only [CharTwo.sub_eq_add,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2 8]
    have sq:W*W=(B*E)^2+(q^256)^2:=by
      rw[←pow_two,id,add_pow_char _ _ 2]
    unfold P C₀
    rw[sq,id,Narrow61.split61,exp]
    unfold E
    simp only [mul_pow,map_pow,←pow_mul]
    ring
  have de:E.natDegree=256*S.e.natDegree:=natDegree_pow _ _
  have en:E≠0:=pow_ne_zero _ f.en
  have de2:(E*E).natDegree=512*S.e.natDegree:=by rw[natDegree_mul en en,de];omega
  have c0:C₀.natDegree≤256:=by
    have t:(linear η Narrow61.base61).natDegree≤128:=linear_degree_le η Narrow61.base61 7 (by decide)
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (by rw[natDegree_pow];omega) ((natDegree_C_mul_le _ _).trans (by omega))))
      ((natDegree_C_mul_le _ _).trans (by omega)))
  have bound:(C₀*(E*E)).natDegree≤256+512*S.e.natDegree:=
    natDegree_mul_le.trans (Nat.add_le_add c0 de2.le)
  let v:=z.natDegree-2*S.e.natDegree
  have dp:P.natDegree=512*S.e.natDegree+256*v:=by
    rw[eq,natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow]
    unfold v;omega
  have pn:P≠0:=by intro zz;rw[zz,natDegree_zero] at dp;unfold v at dp;omega
  have dh:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  obtain ⟨h0,h1⟩:=f.hiAxis61 dh (by decide) p.natDegree (by omega)
  have raw:Packed S 0 256 0 E:=by
    have b:=(f.pack (le_refl _)).2.2.2
    rw[f.len] at b
    exact b
  have alt:Packed S 1 256 p.natDegree E:=by simpa using h0.mul raw
  have both:Packed S (i+1) 512 (j+p.natDegree) P:=
    ((pw.mul pw').add ((pw.mul alt).scale (b^256))).add ((pe.mul (h1.mul raw)).scale (a^256))
  exact price v (by unfold v;omega) (by unfold v;omega) (by unfold v;omega)
    ⟨⟨E*E,mul_ne_zero en en,de2,pe.mul alt⟩,⟨P,pn,dp,both⟩⟩

def Both (η:BF64 →+* F) (e p:F[X]):Prop:=
  (p.natDegree=e.natDegree+16 → Second η e p) ∧
  (p.natDegree=e.natDegree+32 → ∃ c:F,let q:=p-C c*(e*linear η Narrow61.top61)
    q.natDegree=e.natDegree+16 ∧ Second η e q)

theorem both [IsAlgClosed F] (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
    (cap:p.natDegree≤60) (short:p.natDegree=S.e.natDegree+16 → p.natDegree≤51)
    (need:2090+S.U.natDegree<3*R.card) (aligned:Align η S.e p):Both η S.e p:=by
  have ht:=f.top
  have dHi:(Hi).natDegree=8192:=linear_degree η high6 13 (by decide) (by decide +kernel)
  have dl:(Lo).natDegree≤128:=linear_degree_le η low6 7 (by decide)
  obtain ⟨_,_,pu,pe⟩:=f.pack (le_refl _)
  rw[f.len] at pu pe
  constructor
  · intro top
    obtain ⟨h0,h1⟩:=f.hiAxis61 dHi (by decide) p.natDegree (by omega)
    have pw:Packed S 1 256 p.natDegree S.U:=by simpa using h0.mul pu
    have id:S.U=Lo*S.e^256+p^256:=by rw[f.eu,f.len]
    apply reduceTwice η f (by omega) top dl id pe pu pw
    intro j lo hi skip w
    apply price16 η f rt top (short top) need j lo hi skip
    simpa only [one_mul,zero_add] using w
  intro top
  obtain ⟨c,dq⟩:=aligned top
  let a:=p-C c*(S.e*linear η Narrow61.top61)
  change a.natDegree=S.e.natDegree+16 at dq
  refine ⟨c,dq,?_⟩
  let E:=S.e^256
  let B:=Lo+C (c^256)*linear η Narrow61.base61
  let H:=S.U+C (c^256)*(Hi*E)
  have id:H=B*E+a^256:=by
    have sq:a^256=p^256+(C c*(S.e*linear η Narrow61.top61))^256:=by
      unfold a
      rw[CharTwo.sub_eq_add,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2 8]
    unfold H B E
    rw[f.eu,f.len,Narrow61.split61,sq,mul_pow,mul_pow,map_pow]
    ring
  have den:E.natDegree=256*S.e.natDegree:=natDegree_pow _ _
  have db:B.natDegree≤128:=by
    have l:(Lo).natDegree≤128:=linear_degree_le η low6 7 (by decide)
    have b:(linear η Narrow61.base61).natDegree≤128:=linear_degree_le η Narrow61.base61 7 (by decide)
    exact (natDegree_add_le _ _).trans (max_le l ((natDegree_C_mul_le _ _).trans b))
  have bound:(B*E).natDegree≤128+256*S.e.natDegree:=
    natDegree_mul_le.trans (Nat.add_le_add db den.le)
  have dh:H.natDegree=256*S.e.natDegree+4096:=by
    rw[id,natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow]
    omega
  have hn:H≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  obtain ⟨h0,h1⟩:=f.hiAxis61 dHi (by decide) p.natDegree (by omega)
  have base:Packed S 1 256 p.natDegree E:=by simpa using h0.mul pe
  have packed:Packed S 1 256 p.natDegree H:=by
    have hu : Packed S 1 256 p.natDegree S.U := by
      simpa only [one_mul, Nat.add_zero, Nat.zero_add] using h0.mul pu
    have he : Packed S 1 256 p.natDegree (Hi*E) := by
      simpa only [Nat.add_zero, Nat.zero_add] using h1.mul pe
    exact hu.add (he.scale (c^256))
  have v:Axis S 1 256 p.natDegree (256*S.e.natDegree) 4096:=
    ⟨⟨E,pow_ne_zero _ f.en,den,base⟩,⟨H,hn,dh,packed⟩⟩
  apply reduceTwice η f (by omega) dq db id base packed packed
  intro j lo hi skip w
  apply price32 η f rt top cap need v j lo hi skip
  simpa only [two_mul] using w
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Offset63
