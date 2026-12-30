import ProximityPrize.SubmissionBinaryLower.TransferF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect32d78
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2] {S : Source F}
theorem gridD78 {c t d:ℕ} (u:Axis S 1 0 c 0 16384) (v:Axis S 0 128 0 d 8192)
 (e:Offers S 1 256 c (2*d+t)) (lo:10*c<t) (hi:t+10*c<8192) (len:S.ℓ=128):
 Cut S ((57344+3*d+10*c)/10):=by
 let T:Fin 8 ⊕ Fin 4 → ℕ:=Sum.elim (fun i=>3*d+8192*i.val) (fun i=>3*d+8192*i.val+t)
 have offers (i:Fin 8 ⊕ Fin 4):Offers S 2 384 (2*c) (T i):=by
  rcases i with i|i
  ·let a:Fin 3:=⟨min 2 (i.val/2),by omega⟩
   let b:Fin 4:=⟨i.val-2*a.val,by simp only[a];omega⟩
   have s:=(u.mix 2 a).mul (v.mix 3 b)
   simp only [T,Sum.elim_inl]
   convert s using 1 <;> (try simp only[a,b]) <;> omega
  ·let a:Fin 2:=⟨i.val/2,by omega⟩
   let b:Fin 2:=⟨i.val%2,by omega⟩
   have s:=e.mul ((u.mix 1 a).mul (v.mix 1 b))
   simp only [T,Sum.elim_inr]
   convert s using 1 <;> (try simp only[a,b]) <;> omega
 let f:(Fin 8 ⊕ Fin 4) × Fin (10*c+1) → ℕ:=fun z=>T z.1+z.2.val
 have feed (z):Offers S 2 384 (2*c+10*c) (f z):=((offers z.1).shift z.2.val).raise (by omega)
 apply schedule f feed 10 _ (by decide) (by omega)
 ·rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have ha:=a.isLt
  have hb:=b.isLt
  rcases i with i|i <;> rcases j with j|j <;> simp only[f,T,Sum.elim_inl,Sum.elim_inr] at eq
  ·have ij:i.val=j.val:=by omega
   simp [Fin.ext ij,show a=b from Fin.ext (by omega)]
  ·omega
  ·omega
  ·have ij:i.val=j.val:=by omega
   simp [Fin.ext ij,show a=b from Fin.ext (by omega)]
 ·rintro ⟨i,a⟩
  rcases i with i|i <;> simp only[f,T,Sum.elim_inl,Sum.elim_inr] <;> omega
 ·simp only[Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  omega
theorem gridE78 {c t d:ℕ} (u:Axis S 1 0 c 0 16384) (v:Axis S 0 128 0 d 8192)
 (e:Offers S 1 256 c (2*d+t)) (lo:512<=t) (hi:t<=2048) (hc:c<=104) (len:S.ℓ=128):
 Cut S ((49663+9*(8192+d))/24):=by
 let q (i:Fin 4) (j:Fin 10):ℕ:=min i.val ((9-j.val)/2)
 have ub (i:Fin 4) (j:Fin 10):q i j * t <=6144:=Nat.mul_le_mul (show q i j<=3 by unfold q;omega) hi
 let T (i:Fin 4) (j:Fin 10):ℕ:=9*d+8192*(2*(i.val-q i j)+j.val)+q i j*t
 have offers (i:Fin 4) (j:Fin 10):Offers S 3 1152 (3*c) (T i j):=by
  let a:Fin (3-q i j+1):=⟨i.val-q i j,by unfold q;omega⟩
  let b:Fin (9-2*q i j+1):=⟨j.val,by unfold q;omega⟩
  have s:=(e.pow (q i j)).mul ((u.mix (3-q i j) a).mul (v.mix (9-2*q i j) b))
  have qa:q i j<=3:=by unfold q;omega
  have qb:2*q i j<=9:=by omega
  have qc:=Nat.mul_le_mul_right c qa
  have qd:=Nat.mul_le_mul_right d qb
  rw [Nat.mul_add, Nat.mul_left_comm (q i j) 2 d] at s
  simp only[Nat.sub_mul,Nat.mul_assoc] at s qd
  convert s using 1 <;> (try simp only[a,b,T,Nat.sub_mul]) <;> omega
 let f:Fin 4 × Fin 10 × Fin 512 → ℕ:=fun z=>T z.1 z.2.1+z.2.2.val
 have feed (z):Offers S 3 1152 (3*c+511) (f z):=((offers z.1 z.2.1).shift z.2.2.val).raise (by omega)
 apply schedule f feed 24 _ (by decide) (by omega)
 ·rintro ⟨i,j,a⟩ ⟨i',j',b⟩ eq
  have ha:=ub i j
  have hb:=ub i' j'
  simp only[f,T] at eq
  have sq:q i j=q i' j':=by
   rcases lt_trichotomy (q i j) (q i' j') with h|h|h
   ·have m:=Nat.mul_le_mul_right t h
    rw [Nat.succ_mul] at m
    omega
   ·exact h
   ·have m:=Nat.mul_le_mul_right t h
    rw [Nat.succ_mul] at m
    omega
  rw [sq] at eq
  have ab:a=b:=Fin.ext (by omega)
  have ij:2*i.val+j.val=2*i'.val+j'.val:=by have qi:q i j<=i.val:=min_le_left _ _;have qj:q i' j'<=i'.val:=min_le_left _ _;omega
  unfold q at sq
  have ii:i=i':=Fin.ext (by omega)
  have jj:j=j':=Fin.ext (by omega)
  rw [ii,jj,ab]
 ·rintro ⟨i,j,a⟩
  have h:=ub i j
  simp only[f,T]
  have ht:=Nat.mul_le_mul_left (q i j) hi
  have hm:q i j<=i.val:=min_le_left _ _
  omega
 ·simp only[Fintype.card_prod,Fintype.card_fin]
  omega
private theorem u4e_shift {F : Type} [Field F] [CharP F 2] {S : Source F} {h l p h' p' : F[X]}
    (f : Frame S 128 16384 h l p) (hh' : AddPoly h') (ej' : S.J = S.e * h' + p')
    (c' : ℕ) (cc' : max S.e.natDegree p'.natDegree <= c') :
    Packed S 1 0 c' (1 : F[X]) /\ Packed S 1 0 c' h' := by
  have e0 : Packed S 1 0 c' (1 : F[X]) := by
    refine ⟨here S.e, (here_deg S.e).trans ((le_max_left _ _).trans cc'), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one, see_here, pow_one, pow_zero, mul_one, one_mul]
  have e1 : Packed S 1 0 c' h' := by
    refine ⟨here S.e * C h' - here p', ?_, ?_⟩
    . apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc'
      exact max_le (natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact (here_deg S.e).trans (le_max_left _ _)))
        ((here_deg p').trans (le_max_right _ _))
    . intro R _ _ σ x y nil hJ hU he
      rw [ej', eval₂_add, eval₂_mul] at hJ
      simp only [pow_one, pow_zero, one_mul, map_sub, map_mul, see_here, see_eval]
      change S.e.eval₂ σ x * (h'.eval₂ σ (x + y)) = _
      rw [hh' R σ x y]
      linear_combination hJ
  exact ⟨e0, e1⟩
theorem rareGrid78 {R:Finset F} {h l p Q B:F[X]} (f:Frame S 128 16384 h l p)
 (rt:Joint S R) (hd:h.natDegree=16384) (ld:l.natDegree=64)
 (dp:p.natDegree=S.e.natDegree+64) (lo:16384<S.U.natDegree) (hi:S.U.natDegree<=21504)
 (ad:AddPoly Q) (dq:Q.natDegree=64) (db:B.natDegree<=S.e.natDegree) (hp:p=Q*S.e+B) (α β:F)
 (ht:512<=(Q^256+C α*h+C β*Q^128).natDegree /\ (Q^256+C α*h+C β*Q^128).natDegree<=4096) :
 24*R.card<=51000+9*S.U.natDegree:=by
 let c:=S.e.natDegree
 have top:=f.top
 have du:S.U.natDegree=128*c+8192:=by unfold c;omega
 let H:=h+Q
 have dh:H.natDegree=16384:=(natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd
 have hn:H≠0:=by intro hz;rw[hz,natDegree_zero]at dh;omega
 have ah:AddPoly H:=by
  intro A _ _ σ x y
  unfold H
  rw[eval₂_add,eval₂_add,eval₂_add,f.high A σ x y,ad A σ x y]
  ring
 have je:S.J=S.e*H+B:=by unfold H;rw[f.ej,hp];ring
 obtain ⟨hz,hh⟩:=u4e_shift f ah je c (max_le le_rfl db)
 obtain ⟨_,_,uu,ee⟩:=f.pack le_rfl
 rw[f.len] at uu ee
 have u:Axis S 1 0 c 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,hz⟩,⟨H,hn,dh,hh⟩⟩
 have v:Axis S 0 128 0 (128*c) 8192:=⟨⟨_,pow_ne_zero _ f.en,natDegree_pow _ _,ee⟩,⟨_,f.un,du,uu⟩⟩
 let E:=S.U^2+C α*(H*(S.e^128)^2)+C β*(S.U*S.e^128)
 have pack:Packed S 1 256 c E:=by
  have u2:Packed S 1 256 c (S.U^2):=by simpa using hz.mul (uu.pow 2)
  have h2:Packed S 1 256 c (H*(S.e^128)^2):=hh.mul (ee.pow 2)
  have uv:Packed S 1 256 c (S.U*S.e^128):=by simpa using hz.mul (uu.mul ee)
  exact (u2.add (h2.scale α)).add (uv.scale β)
 let W:=Q^256+C α*h+C β*Q^128
 let V:=l*S.e^128+B^128
 have uw:S.U=Q^128*S.e^128+V:=by
  rw [f.eu,f.len,hp,show (Q*S.e+B)^128=(Q*S.e)^128+B^128 from add_pow_char_pow _ _ 2 7,mul_pow]
  unfold V
  ring
 have ev:E=W*S.e^256+(V^2+C α*(Q*S.e^256)+C β*(V*S.e^128)):=by
  unfold E W H
  rw [uw,add_pow_char _ _ 2]
  ring
 have dv:V.natDegree<=128*c+64:=by
  have h1:=natDegree_mul_le (p:=l) (q:=S.e^128)
  rw[natDegree_pow] at h1
  have h2:=natDegree_pow B 128
  unfold c
  exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
 have dv2:(V^2+C α*(Q*S.e^256)+C β*(V*S.e^128)).natDegree<=256*c+128:=by
  have ee1:(S.e^128).natDegree=128*c:=natDegree_pow _ _
  have ee2:(S.e^256).natDegree=256*c:=natDegree_pow _ _
  have v2:=natDegree_pow V 2
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_)
  ·exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
  ·exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
 change 512<=W.natDegree /\ W.natDegree<=4096 at ht
 have wn:W≠0:=by intro z;rw[z,natDegree_zero]at ht;omega
 have de:(W*S.e^256).natDegree=W.natDegree+256*c:=by rw[natDegree_mul wn (pow_ne_zero _ f.en),natDegree_pow]
 have deg:E.natDegree=2*(128*c)+W.natDegree:=by
  rw[ev,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have en:E≠0:=by intro z;rw[z,natDegree_zero]at deg;omega
 have col:Offers S 1 256 c (2*(128*c)+W.natDegree):=⟨_,en,deg,pack⟩
 by_cases t:W.natDegree<=2048
 ·have :=cut_card (gridE78 u v col ht.1 t (by omega) f.len) rt
  omega
 ·have :=cut_card (gridD78 u v col (by omega) (by omega) f.len) rt
  omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect32d78
