import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
set_option Elab.async false
set_option linter.all false
section LocalBCert
namespace cQs
section Core
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def SH:Nat:=80
def B80:Nat:=1 <<< SH
def M80:Nat:=B80-1
lemma bAy:B80=2^SH:=by
 simp[B80,Nat.shiftLeft_eq]
lemma cdw:0 < B80:=by
 rw[bAy];exact Nat.pow_pos (by decide)
lemma epT(x:Nat):x >>> SH=x/B80:=by
 rw[Nat.shiftRight_eq_div_pow,bAy]
lemma eot(x:Nat):x &&& M80=x % B80:=by
 have h:M80=2^SH-1:=by simp[M80,bAy]
 rw[h,bAy,Nat.and_two_pow_sub_one_eq_mod]
structure KH where
 p:Nat
 n:Nat
 r:Nat
inductive ak0 (B:Nat):(Nat->Nat)->Nat->Nat->Prop where
 | done {m:Nat}:ak0 B (fun _=>0) 0 m
 | step {f:Nat->Nat}{v m:Nat}(c:Nat):
  ak0 B f v m->c<=m ->
  ak0 B (fun j=>match j with | 0=>c | j+1=>f j) (c+B*v) m
lemma ak0.weaken{B:Nat}{f:Nat->Nat}{v a b:Nat}
  (e:ak0 B f v a)(d:a<=b):ak0 B f v b:=by
 induction e with
 | done=>exact .done
 | step c _ hc ih=>exact .step c (ih d) (Nat.le_trans hc d)
lemma ak0.add{B:Nat}{d a:Nat->Nat}{g c f b:Nat}
    (h:ak0 B d g f)(e:ak0 B a c b):
    ak0 B (fun j=>d j+a j) (g+c) (f+b):=by
  induction h generalizing a c b with
  | done=>simpa [Nat.zero_add] using e.weaken (Nat.le_add_left _ _)
  | @step f₁' v₁' m₁' c₁ hf₁ hc₁ ih =>
    cases e with
    | done=>simpa [Nat.add_zero] using (ak0.step c₁ hf₁ hc₁).weaken (Nat.le_add_right _ _)
    | @step f₂' v₂' m₂' c₂ hf₂ hc₂ =>
      have k:(fun j=>(match j with | 0=>c₁ | j+1=>f₁' j) +
          (match j with | 0=>c₂ | j+1=>f₂' j)) =
          (fun j=>match j with | 0=>c₁+c₂ | j+1=>f₁' j+f₂' j):=by
        funext j;cases j<;>rfl
      have l:(c₁+B*v₁')+(c₂+B*v₂')=(c₁+c₂)+B*(v₁'+v₂'):=by
        rw[Nat.mul_add];omega
      rw[k,l]
      exact .step (c₁+c₂) (ih hf₂) (Nat.add_le_add hc₁ hc₂)
lemma ak0.scale{B:Nat}{f:Nat->Nat}{v m:Nat}(k:Nat)
  (hf:ak0 B f v m):ak0 B (fun j=>k*f j) (k*v) (k*m):=by
 induction hf with
 | done =>
  have a:(fun _:Nat=>k*0)=fun _=>0:=by funext _;simp
  rw[a,Nat.mul_zero];exact .done
 | @step f' v' m' c _ hc ih =>
  have hf:(fun j=>k*(match j with | 0=>c | j+1=>f' j)) =
    (fun j=>match j with | 0=>k*c | j+1=>k*f' j):=by
   funext j;cases j<;>rfl
  have b:k*(c+B*v')=k*c+B*(k*v'):=by
   rw[Nat.mul_add,Nat.mul_left_comm]
  rw[hf,b]
  exact .step (k*c) ih (Nat.mul_le_mul_left k hc)
lemma ak0.zero_eq{B:Nat}(e:0 < B){f:Nat->Nat}{v m:Nat}
  (h:ak0 B f v m)(g:v=0): ∀ j,f j=0:=by
 induction h with
 | done=>intro _;rfl
 | @step f' v' _ c _ _ ih =>
  have a:c=0:=by omega
  have b:v'=0:=by
   have:B*v'=0:=by omega
   rcases Nat.mul_eq_zero.mp this with d | d
   ·omega
   ·exact d
  intro j;cases j with
  | zero=>exact a
  | succ j=>exact ih b j
lemma ak0.eqz{B:Nat}(q:0 < B){k a:Nat->Nat}{o e n d:Nat}
  (b:n < B)(c:d < B)(p:ak0 B k o n)(m:ak0 B a e d)
  (f:o=e): ∀ j,k j=a j:=by
 induction p generalizing a e d with
 | done=>intro j;exact(ak0.zero_eq q m f.symm j).symm
 | @step f₁' v₁' m₁' c₁ h₁' hc₁ ih =>
  cases m with
  | done=>intro j;exact ak0.zero_eq q (.step c₁ h₁' hc₁) f j
  | @step f₂' v₂' m₂' c₂ h₂' hc₂ =>
   have g:c₁ < B:=Nat.lt_of_le_of_lt hc₁ b
   have h:c₂ < B:=Nat.lt_of_le_of_lt hc₂ c
   have l:=congrArg (· % B) f
   rw[Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt h] at l
   subst l
   have r:v₁'=v₂':=Nat.eq_of_mul_eq_mul_left q (Nat.add_left_cancel f)
   intro j;cases j with
   | zero=>rfl
   | succ j=>exact ih b c h₂' r j
lemma ak0.head_tail{B:Nat}(b:0 < B){f:Nat->Nat}{v m:Nat}
    (d:m < B)(h:ak0 B f v m):
    f 0=v % B/\ak0 B (fun j=>f (j+1)) (v/B) m:=by
  cases h with
  | done=>exact⟨by simp,by simpa using ak0.done⟩
  | step c h' hc =>
    have a:c < B:=Nat.lt_of_le_of_lt hc d
    exact⟨by rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a],
           by rw[Nat.add_mul_div_left _ _ b,Nat.div_eq_of_lt a,Nat.zero_add];exact h'⟩
def ag8:List Int->(Nat->Int)->Int
 | [],_=>0
 | x::xs,f=>f 0*x+ag8 xs (fun j=>f (j+1))
lemma a8L(env:List Int):ag8 env (fun _=>0)=0:=by
 induction env with
 | nil=>rfl
 | cons _ _ ih=>simp[ag8,ih]
lemma byD(env:List Int)(a b:Nat->Int):
  ag8 env (fun j=>a j+b j)=ag8 env a+ag8 env b:=by
 induction env generalizing a b with
 | nil=>simp[ag8]
 | cons _ _ ih=>simp only[ag8,ih];ring
lemma cbm(env:List Int)(k:Int)(f:Nat->Int):
  ag8 env (fun j=>k*f j)=k*ag8 env f:=by
 induction env generalizing f with
 | nil=>simp[ag8]
 | cons _ _ ih=>simp only[ag8,ih];ring
lemma byu(env:List Int){a b:Nat->Int}(h: ∀ j,a j=b j):
  ag8 env a=ag8 env b:=by
 induction env generalizing a b with
 | nil=>rfl
 | cons _ _ ih=>simp only[ag8,h 0,ih (fun j=>h (j+1))]
def aLx(env:List Int)(r:KH):Prop:=
 ∃ fp fn:Nat->Nat,
  ak0 B80 fp r.p r.r/\ak0 B80 fn r.n r.r /\
  ag8 env (fun j=>(fp j:Int)-(fn j:Int))<=0
def ama(env:List Int):List KH->Prop
 | []=>True
 | r::rs=>aLx env r/\ama env rs
lemma enN(env:List Int):aLx env ⟨0,0,0⟩ :=
 ⟨fun _=>0,fun _=>0, .done, .done,by simp[a8L]⟩
lemma eod{env:List Int}{a b:KH}
  (c:aLx env a)(d:aLx env b):
  aLx env ⟨a.p+b.p,a.n+b.n,a.r+b.r⟩ := by
 obtain⟨fp₁,fn₁,hp₁,hn₁,he₁⟩ := c
 obtain⟨fp₂,fn₂,hp₂,hn₂,he₂⟩ := d
 refine⟨fun j=>fp₁ j+fp₂ j,fun j=>fn₁ j+fn₂ j,hp₁.add hp₂,hn₁.add hn₂, ?_⟩
 have e:ag8 env (fun j=>((fp₁ j+fp₂ j:Nat):Int)-((fn₁ j+fn₂ j:Nat):Int)) =
   ag8 env (fun j=>(fp₁ j:Int)-(fn₁ j:Int)) +
   ag8 env (fun j=>(fp₂ j:Int)-(fn₂ j:Int)):=by
  rw[<- byD];apply byu;intro j;push_cast;ring
 rw[e];linarith
lemma ena{env:List Int}(k:Nat){r:KH}(h:aLx env r):
  aLx env ⟨k*r.p,k*r.n,k*r.r⟩ := by
 obtain⟨fp,fn,hp,hn,he⟩ := h
 refine⟨fun j=>k*fp j,fun j=>k*fn j,hp.scale k,hn.scale k, ?_⟩
 have a:ag8 env (fun j=>((k*fp j:Nat):Int)-((k*fn j:Nat):Int)) =
   (k:Int)*ag8 env (fun j=>(fp j:Int)-(fn j:Int)):=by
  rw[<- cbm];apply byu;intro j;push_cast;ring
 rw[a]
 exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) he
def a2O:Nat->List KH->List KH
 | 0,rs=>rs
 | _,[]=>[]
 | k+1,_::rs=>a2O k rs
lemma cQy{env:List Int}: ∀ (k:Nat)(rs:List KH),ama env rs->ama env (a2O k rs)
 | 0,_,h=>h
 | _+1,[],_=>trivial
 | k+1,_::rs,⟨_,hrs⟩ => cQy k rs hrs
def bOB(a:KH):Bool:=
 Nat.blt a.r B80 && ((a.p >>> SH) == (a.n >>> SH)) && Nat.blt (a.n &&& M80) (a.p &&& M80)
def bcP:Nat->List KH->Nat->KH->Bool
 | 0,_,_,acc=>bOB acc
 | fuel+1,ctx,wpack,acc =>
  if wpack == 0 then bOB acc
  else
   let d:=wpack &&& 63
   let e:=(wpack >>> 6) &&& 15
   let b:=if e == 15 then 128 else (e+1)*4
   let a:=wpack >>> 10
   let w:=a &&& ((1 <<< b)-1)
   let c:=a >>> b
   match a2O d ctx with
   | []=>false
   | row::tail =>
    bcP fuel tail c ⟨acc.p+w*row.p,acc.n+w*row.n,acc.r+w*row.r⟩
def btg(b:List KH)(a:Nat):Bool:=
 bcP 32 b a ⟨0,0,0⟩
lemma cOe{xs:List Int}{b:KH}
  (d:aLx (1::xs) b)(c:bOB b=true):False:=by
 simp only[bOB,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,epT,eot] at c
 obtain⟨⟨hR,hdiv⟩,hmod⟩ := c
 obtain⟨fp,fn,hp,hn,he⟩ := d
 obtain⟨hp0,hpt⟩ := hp.head_tail cdw hR
 obtain⟨hn0,hnt⟩ := hn.head_tail cdw hR
 have a:=ak0.eqz cdw hR hR hpt hnt hdiv
 have e:ag8 xs (fun j=>(fp (j+1):Int)-(fn (j+1):Int))=0:=by
  rw[<- a8L xs];apply byu;intro j;simp[a j]
 simp only[ag8,e,add_zero,mul_one] at he
 omega
lemma bW7{xs:List Int}:
    ∀ (fuel:Nat)(ctx:List KH)(wpack:Nat)(acc:KH),
      ama (1::xs) ctx->aLx (1::xs) acc ->
      bcP fuel ctx wpack acc=true->False
  | 0,_,_,_,_,hv,hok=>cOe hv hok
  | fuel+1,ctx,wpack,acc,hctx,hv,hok=>by
    unfold bcP at hok
    split at hok
    ·exact cOe hv hok
    · dsimp only at hok
      have a:=cQy (wpack &&& 63) ctx hctx
      cases hd:a2O (wpack &&& 63) ctx with
      | nil=>rw[hd] at hok;cases hok
      | cons row tail =>
        rw[hd] at hok a
        exact bW7 fuel tail _ _ a.2 (eod hv (ena _ a.1)) hok
def kY:List Int->Nat->Int
 | [],_=>0
 | x::_,0=>x
 | _::xs,j+1=>kY xs j
def lA(env:List Int):List (Nat×Int)->Int
 | []=>0
 | (j,c)::ts=>c*kY env j+lA env ts
lemma eob(env:List Int)(a:List (Nat×Int)):
  lA env (a.map fun p=>(p.1,-p.2))=-lA env a:=by
 induction a with
 | nil=>simp[lA]
 | cons p a ih=>simp[lA,ih];ring
def aRa(a:KH)(p:Nat×Int):KH:=
 let(j,c):=p
 let k:=c.natAbs <<< (j*SH)
 if c>=0 then ⟨a.p+k,a.n,a.r+c.natAbs⟩
 else ⟨a.p,a.n+k,a.r+c.natAbs⟩
def Rw(a:List (Nat×Int)):KH:=
 a.foldl aRa ⟨0,0,0⟩
lemma cPG(j c:Nat):
  ak0 B80 (fun i=>if i=j then c else 0) (c <<< (j*SH)) c:=by
 induction j with
 | zero =>
  have a:(fun i:Nat=>if i=0 then c else 0) =
    (fun i:Nat=>match i with | 0=>c | _+1=>0):=by
   funext i;cases i<;>rfl
  rw[a,Nat.zero_mul,Nat.shiftLeft_zero]
  simpa [Nat.mul_zero,Nat.add_zero] using ak0.step (B:=B80) c ak0.done (Nat.le_refl c)
 | succ j ih =>
  have a:(fun i:Nat=>if i=j+1 then c else 0) =
    (fun i:Nat=>match i with | 0=>0 | i+1=>if i=j then c else 0):=by
   funext i;cases i<;>simp
  have b:c <<< ((j+1)*SH)=0+B80*(c <<< (j*SH)):=by
   rw[Nat.zero_add,Nat.shiftLeft_eq,Nat.shiftLeft_eq,bAy,
     Nat.add_mul,Nat.one_mul,Nat.pow_add];ring
  rw[a,b]
  exact ak0.step 0 ih (Nat.zero_le c)
lemma cO7(env:List Int)(j:Nat)(c:Int):
  ag8 env (fun i=>if i=j then c else 0)=c*kY env j:=by
 induction env generalizing j with
 | nil=>simp[ag8,kY]
 | cons x xs ih =>
  cases j with
  | zero=>simp[ag8,kY,a8L]
  | succ j=>simp[ag8,kY,ih j]
lemma epz(env:List Int)(k:List (Nat×Int)):
    ∀ a e d,
      ak0 B80 e a.p a.r->ak0 B80 d a.n a.r ->
      ∃ fp' fn',
        ak0 B80 fp' (k.foldl aRa a).p (k.foldl aRa a).r /\
        ak0 B80 fn' (k.foldl aRa a).n (k.foldl aRa a).r /\
        ag8 env (fun i=>(fp' i:Int)-(fn' i:Int)) =
        ag8 env (fun i=>(e i:Int)-(d i:Int))+lA env k:=by
  induction k with
  | nil =>
    intro a e d m l
    exact⟨e,d,m,l,by simp[lA]⟩
  | cons p k ih =>
    intro a e d m l
    rcases p with ⟨j,c⟩
    simp only[List.foldl_cons,aRa,lA]
    split_ifs with o
    · have g:=m.add (cPG j c.natAbs)
      have f:=l.weaken (Nat.le_add_right a.r c.natAbs)
      obtain⟨fp',fn',hp',hn',he'⟩ := ih ⟨a.p+c.natAbs <<< (j*SH),a.n,a.r+c.natAbs⟩ _ _ g f
      refine⟨fp',fn',hp',hn', ?_⟩
      have h:ag8 env (fun i=>((e i+if i=j then c.natAbs else 0:Nat):Int)-(d i:Int)) =
          ag8 env (fun i=>(e i:Int)-(d i:Int))+c*kY env j:=by
        rw[<- cO7 env j c, <- byD]
        apply byu;intro i
        by_cases b:i=j
        ·subst b;simp only[ite_true];push_cast;rw[abs_of_nonneg o];ring
        ·simp[b]
      linarith
    · have g:=m.weaken (Nat.le_add_right a.r c.natAbs)
      have f:=l.add (cPG j c.natAbs)
      obtain⟨fp',fn',hp',hn',he'⟩ := ih ⟨a.p,a.n+c.natAbs <<< (j*SH),a.r+c.natAbs⟩ _ _ g f
      refine⟨fp',fn',hp',hn', ?_⟩
      have h:ag8 env (fun i=>(e i:Int)-((d i+if i=j then c.natAbs else 0:Nat):Int)) =
          ag8 env (fun i=>(e i:Int)-(d i:Int))+c*kY env j:=by
        rw[<- cO7 env j c, <- byD]
        apply byu;intro i
        by_cases b:i=j
        ·subst b;simp only[ite_true];push_cast;rw[abs_of_neg (by omega)];ring
        ·simp[b]
      linarith
lemma aks{env:List Int}{a:List (Nat×Int)}
  (h:lA env a<=0):aLx env (Rw a):=by
 obtain⟨fp,fn,hp,hn,he⟩ := epz env a ⟨0,0,0⟩ (fun _=>0) (fun _=>0) .done .done
 have b:ag8 env (fun _=>((0:Nat):Int)-((0:Nat):Int))=0:=by
  simpa using a8L env
 exact⟨fp,fn,hp,hn,by linarith⟩
def aep:List KH->List KH->List KH
 | [],ctx=>ctx
 | r::rs,ctx=>r::aep rs ctx
lemma cQz{env:List Int}: ∀ {rs ctx:List KH},
  ama env rs->ama env ctx->ama env (aep rs ctx)
 | [],_,_,hctx=>hctx
 | _::_,_,⟨hr,hrs⟩,hctx=>⟨hr,cQz hrs hctx⟩
def cb4(env:List Int)(d:List (List KH)):Prop:=
 ∃ br∈d,ama env br
def ccU(env:List Int)(ds:List (List (List KH))):Prop:=
 ∀ d∈ds,cb4 env d
def bm1:Nat->List (List (List KH))->Option (List (List KH))
 | _,[]=>none
 | 0,d::_=>some d
 | k+1,_::ds=>bm1 k ds
lemma eoq{env:List Int}{k:Nat}{ds:List (List (List KH))}{a:List (List KH)}
  (b:ccU env ds)(h:bm1 k ds=some a):cb4 env a:=by
 induction ds generalizing k with
 | nil=>simp[bm1] at h
 | cons d0 ds ih =>
  cases k with
  | zero=>simp[bm1] at h;subst h;exact b d0 (by simp)
  | succ k=>exact ih (fun x c=>b x (by simp[c])) h
mutual
inductive aNy where
 | L (w:Nat)
 | S (idx:Nat)(t:Int)(a b:aNy)
 | SLin (ts:List (Nat×Int))(t:Int)(a b:aNy)
 | D (k:Nat)(bs:bAT)
inductive bAT where
 | nil
 | cons (h:aNy)(t:bAT)
end
mutual
def aOV(ds:List (List (List KH)))(c:List KH):aNy->Bool
 | .L w=>btg c w
 | .S idx t a b =>
  aOV ds (Rw [(0,-t),(idx,1)]::c) a &&
  aOV ds (Rw [(0,t+1),(idx,-1)]::c) b
 | .SLin ts t a b =>
  aOV ds (Rw ((0,-t)::ts)::c) a &&
  aOV ds (Rw ((0,t+1)::ts.map fun p=>(p.1,-p.2))::c) b
 | .D k bs =>
  match bm1 k ds with
  | none=>false
  | some brs=>bN5 ds c brs bs
def bN5(ds:List (List (List KH)))(a:List KH):
  List (List KH)->bAT->Bool
 | [], .nil=>true
 | r::rs, .cons t ts=>aOV ds (aep r a) t && bN5 ds a rs ts
 | _,_=>false
end
mutual
lemma aUx{xs:List Int}{ds:List (List (List KH))}
    (c:ccU (1::xs) ds):
    ∀ (t:aNy)(ctx:List KH),ama (1::xs) ctx->aOV ds ctx t=true->False
  | .L w,ctx,hctx,hok=>bW7 32 ctx w ⟨0,0,0⟩ hctx (enN _) hok
  | .S idx t a b,ctx,hctx,hok=>by
    simp only[aOV,Bool.and_eq_true] at hok
    rcases le_or_gt (kY (1::xs) idx) t with e | d
    · apply aUx c a _ _ hok.1
      exact⟨aks (by simp[lA,kY];omega),hctx⟩
    · apply aUx c b _ _ hok.2
      exact⟨aks (by simp[lA,kY];omega),hctx⟩
  | .SLin ts t a b,ctx,hctx,hok=>by
    simp only[aOV,Bool.and_eq_true] at hok
    rcases le_or_gt (lA (1::xs) ts) t with e | d
    · apply aUx c a _ _ hok.1
      exact⟨aks (by simp[lA,kY];omega),hctx⟩
    · apply aUx c b _ _ hok.2
      exact⟨aks (by simp[lA,kY,eob];omega),hctx⟩
  | .D k bs,ctx,hctx,hok=>by
    unfold aOV at hok
    cases hg:bm1 k ds with
    | none=>rw[hg] at hok;cases hok
    | some brs =>
      rw[hg] at hok
      exact cOa c bs brs ctx hctx (eoq c hg) hok
lemma cOa{xs:List Int}{ds:List (List (List KH))}
  (a:ccU (1::xs) ds):
  ∀ (bs:bAT)(brs:List (List KH))(ctx:List KH),
   ama (1::xs) ctx->cb4 (1::xs) brs->bN5 ds ctx brs bs=true->False
 | .nil,[],_,_,⟨_,hmem,_⟩,_=>by cases hmem
 | .nil,_::_,_,_,_,hok=>by cases hok
 | .cons _ _,[],_,_,_,hok=>by cases hok
 | .cons t ts,r::rs,ctx,hctx,⟨br,hmem,ao9⟩,hok=>by
  simp only[bN5,Bool.and_eq_true] at hok
  cases hmem with
  | head=>exact aUx a t _ (cQz ao9 hctx) hok.1
  | tail _ hmem'=>exact cOa a ts rs ctx hctx ⟨br,hmem',ao9⟩ hok.2
end
def c5S:List aNy->bAT
 | [] => .nil
 | t::ts => .cons t (c5S ts)
abbrev R:=Rw
abbrev V:= @aks
def D'(k:Nat)(a:List aNy):aNy:= .D k (c5S a)
end Core
end cQs
end LocalBCert
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
open cQs cQs.aNy
private def bc0:=L 0x1000400
private def bc1:=L 0x401440b400a00040044040
private def bc2:=L 0x100c400
private def bc3:=L 0x1004400
private def bc4:=L 0x41a1000800
private def bc5:=L 0x1008400
private def bc6:=L 0x1413d00814100404140100404281006040
private def bc7:=L 0x1010400
private def bc8:=L 0x41b1000800
private def bc9:=L 0x4191000800
private def c5O:=L 0x106040110144002000800
private def c5P:=L 0x100440510008001000800
private def dSR:=L 0x1809a00868401a10e80030110400341045040
private def dtM:=L 0xc9f4040c5ebcb14020162c5046a59014011aec05048209d1446db3e4006eeb9071e3008504800651858518b888d003c601050122736140
private def c5Q:=L 0x411c007c008019400
private def c5R:=L 0x403101c4011034800
private def eVg:=L 0x403101c4011030800
private def eVh:=L 0x40010048041004400
private def gM5:=L 0x982d3006065d97401841791a526017d49894421951cf60118bffa5836e100ad8db01811a03aa160b0111a5442c2c548601537b5540
private def dSS:=L 0x4212000400
private def dST:=L 0x4181000800
private def dSU:=L 0x4121008800
private def dSV:=L 0x4101000800
private def gM6:=L 0x375640141dc37005108920d9408aa66415fabe1d411840a15068003f1c40504a2bb554213527750095fdc1423081425060562d00
private def gM7:=L 0x11113806153095e6180dc6ae850173c3ed4059765806137b557d4038539750e1b9cb54034e31d7605044689242050b64c03540
private def gM8:=L 0x801dc02700840330044041e0005040
private def gM9:=L 0x700e005701dc021010450401003800
private def gNa:=L 0x18e6d006047850755843db52e503e64790452c807502f3a1054312101c665014134ade1508bb925544883a6050071291d40
private def gNb:=L 0x400840c4009005800100010106000
private def gNc:=L 0x280717106807a000c04410005040
private def gNd:=L 0x2007800a00410004041141044040
private def gNe:=L 0x1010409100840010120052004800
private def gNf:=L 0x1000402100040620008001000800
private def gNg:=L 0x520b2051447e36e18032c8303d459d0011e4780610b2444d40b43eb40cc05125409423eb5074021b6da0504c0512540
private def gNh:=L 0x588a01411b6932510db67d00ddd731753079011cbe640440064fa0404c52290234792401a7f2102397cc40472f9900
private def eVi:=L 0x10098041004400
private def gNi:=L 0x3000c00fc00800040418105400
private def dSW:=L 0x1020400
private def gNj:=L 0xc00300480100404181045040
private def gNk:=L 0x4091008400100c4062004800
private def gNl:=L 0x403101c40110388032001000
private def gNm:=L 0x302d00d6000c004000400
private def kjo:=L 0x103440f40084002000400
private def gNn:=L 0x103440f40044011004800
private def gNo:=L 0x102c40d20004001008800
private def gNp:=L 0x102c40d20004001004800
private def gNq:=L 0x102c40d20004001000800
private def gNr:=L 0x101040710044088014800
private def eVj:=L 0x4201000800
private def eVk:=L 0x41c1000800
private def eVl:=L 0x41a2000400
private def eVm:=L 0x4182000400
private def eVn:=L 0x40f2008400
private def gNs:=L 0x4028036004101085040
private def gNt:=L 0x3409f0020041001400
private def gNu:=L 0x81040054021000800
private def gNv:=L 0x81040054002005c00
private def gNw:=L 0x409101c4081000800
private def gNx:=L 0x40510044091018800
private def gNy:=L 0x40310244091000800
private def gNz:=L 0x403101c4011038800
private def gNA:=L 0xd02a004410005040
private def gNB:=L 0x302d00f4000400
private def kjp:=L 0x203d4021004800
private def gNC:=L 0x100c4061000800
private def gND:=L 0x10084081000800
private def kjq:=L 0x404180352042101170071410440320114804090100c00
private def gNE:=L 0x8001004400
private def gNF:=L 0x4272000400
private def gNG:=L 0x4202000400
private def gNH:=L 0x41d1000800
private def gNI:=L 0x41b2000400
private def gNJ:=L 0x4192000400
private def gNK:=L 0x4171000800
private def gNL:=L 0x4151000800
private def gNM:=L 0x4141000800
private def gNN:=L 0x4132000400
private def gNO:=L 0x4131000800
private def gNP:=L 0x4102014400
private def gNQ:=L 0x4102010400
private def gNR:=L 0x410200c400
private def gNS:=L 0x4102008400
private def gNT:=L 0x40f200c400
private def kjr:=L 0x101484045c01c5041103880418008804048100c00
private def kjs:=L 0xa0511102130095010440e50100f0401410088080
private def kjt:=L 0x4041804c904924104c0c881011040201006040
private def kju:=L 0x4010480543c1260041503a0040601011040
private def kjv:=L 0x28104505e501044035012cf040c00044080
private def kjw:=L 0x281045054c0254041103940403c10044080
private def kjx:=L 0x20108011005805202d003100f0002002000
private def kjy:=L 0x141144001411c804114122004328100a040
private def kjz:=L 0x141144001411c804114122004228100a040
private def kjA:=L 0x5042801dc027008403300f80410100a040
private def jjy:=L 0x141410085011050401000a040141007040
private def jjz:=L 0x1409801cc023019403600440210106800
private def jjA:=L 0x14002010c038014c0f100c4042a001800
private def jjB:=L 0x10106014f024804520100604050084440
private def gk7:=L 0x1018400
private def jjC:=L 0x800501454125d84170384040c0008840
private def jjD:=L 0x401c4041401c40411030a04014106000
private def jjE:=L 0x14108404210010071010500728102000
private def jjF:=L 0xc008404210010071010500718102000
private def jjG:=L 0xa0054143024504514103c0010091040
private def jjH:=L 0x40048142a124ec458001800e0084440
private def jjI:=L 0x50472110450488011040014100a040
private def jjJ:=L 0x50472010450488010040114100a040
private def jjK:=L 0x400dc0014116002701c40728103800
private def jjL:=L 0x40014118804114120504080100a040
private def jjM:=L 0x3007800084084c4100c01a41037040
private def jjN:=L 0x30041028504130104a040141005040
private def jjO:=L 0x504814154401c000504120104a040
private def jjP:=L 0x444620138401d030a040141090040
private def jjQ:=L 0x3024c083016800300100020005040
private def jjR:=L 0x50320043008c065016802100d800
private def jjS:=L 0x300c407500440b40008004000800
private def jjT:=L 0x280716106807a004408301105040
private def jjU:=L 0x280716106807a0044073010c5040
private def jjV:=L 0x280716106807a000c04010045040
private def jjW:=L 0x201cc01205080110150016001000
private def jjX:=L 0x1c03a01c5c41a01c400301105040
private def jjY:=L 0x1c03a01c5c41a01c4003010c5040
private def jjZ:=L 0x1c03a01c5c41a01c400301045040
private def jj0:=L 0x18051a10680aa000c04010005040
private def jj1:=L 0x18051a106809a000c04010045040
private def jj2:=L 0x102440d2000c0010004001001800
private def jj3:=L 0x102440c2000c0010004001001800
private def jj4:=L 0x1008141030004000c04010005040
private def jj5:=L 0x1007101050071010440fc0005040
private def jj6:=L 0x40820106807a004c040a00c5040
private def jj7:=L 0x40820106807a004c040a0045040
private def jj8:=L 0x40820106807a004c040a0005040
private def jj9:=L 0x4043401c4041402040114106000
private def jka:=L 0x402801e00280244040101005040
private def jkb:=L 0x400a0185841a016803301005040
private def jkc:=L 0x400a0185841a016800301005040
private def jkd:=L 0x3403401c4441401c401c0085040
private def jke:=L 0x24151007400802ca04014106000
private def jkf:=L 0x20028008401c030604010106000
private def jkg:=L 0x4043401c40414020401c006000
private def jkh:=L 0x1c037012002703040014103800
private def jki:=L 0x14068010c0d5010402a0044040
private def jkj:=L 0xc01040b1410c5044281008040
private def jkk:=L 0xc01040b14108a040141008040
private def jkl:=L 0x40a201d802200a00040004040
private def jkm:=L 0x14164400c0045040281008040
private def jkn:=L 0x1412f00a100c5046281008040
private def jko:=L 0x1412f00a100c5044281008040
private def jkp:=L 0x1410c5042101b00b281048040
private def jkq:=L 0x14108505510108043c000a040
private def jkr:=L 0x1410850421023009281008040
private def jks:=L 0x14108408c0345046281008040
private def jkt:=L 0x14108408c0345044281008040
private def jku:=L 0x14108408c030a040141048040
private def jkv:=L 0x1410440c281005042c0048040
private def jkw:=L 0x1112f4091010a040141008040
private def jkx:=L 0x1112f40910105046281008040
private def jky:=L 0x1112f40910105044281008040
private def jkz:=L 0x1112f409100ca040141008040
private def jkA:=L 0x1003305b800700a801d004400
private def jkB:=L 0xc03101d40110290024000800
private def jkC:=L 0xc03101d40110248034001000
private def jkD:=L 0xc03101d40110208034001000
private def jkE:=L 0xc01040b10108804010101000
private def jkF:=L 0x8011010c0110848006001000
private def jkG:=L 0x40740044074018c001009400
private def jkH:=L 0x403201440a40044011000800
private def jkI:=L 0x403101c40110348032001000
private def jkJ:=L 0x4021008405100c8001000800
private def jkK:=L 0x1012c5041401c400c0105040
private def jkL:=L 0x1012c5041401c400c0085040
private def jkM:=L 0x10108408c030804010105000
private def jkN:=L 0x101084042102300920101000
private def jkO:=L 0xc01e003d0244011010d400
private def jkP:=L 0xc01e003d02440110109400
private def jkQ:=L 0xc01e003d02440110101400
private def jkR:=L 0x800a015101200910103000
private def jkS:=L 0x4058400400600040004040
private def jkT:=L 0x4008404210230098001000
private def jkU:=L 0x1054400300a00040004040
private def jkV:=L 0x10108408c0320004005000
private def jkW:=L 0x502cc0ca0014031006000
private def jkX:=L 0x5008815700d000a000800
private def jkY:=L 0x302d00c6000c004000400
private def jkZ:=L 0x302540710068005002000
private def jk0:=L 0x300b10005040141008040
private def jk1:=L 0x300a801004013c1005040
private def jk2:=L 0x300914104409141008040
private def jk3:=L 0x3004102850413010c5040
private def jk4:=L 0x300410285041301085040
private def jk5:=L 0x200442d40008004004c00
private def jk6:=L 0x103440e40084002000400
private def jk7:=L 0x103440e40044011004800
private def jk8:=L 0x10308011026000100c800
private def jk9:=L 0x103080110260001004800
private def jla:=L 0x103080110260001000800
private def jlb:=L 0x102c40c20004001008800
private def jlc:=L 0x102c40c20004001004800
private def jld:=L 0x102c40c20004001000800
private def jlf:=L 0x101040710204058004800
private def jlg:=L 0x101040710204028004800
private def jlh:=L 0x101040710044088018800
private def jli:=L 0x10104071004408800c800
private def jlj:=L 0x101040710044088008800
private def jlk:=L 0x101040710044088004800
private def jll:=L 0x101040610044068000800
private def jlm:=L 0x1010405100440b8004800
private def jln:=L 0x1010405100440a8008800
private def jlp:=D' 4 [bc3,L 0x405100440a1008800,L 0x101b00d801045040,L 0x406c033c008005400,jlm,jj0,L 0x419200c400,L 0x4191010400]
private def jlq:=D' 4 [jkr,L 0x403101c4011020800,jkN,jkT,jjE,jjF,eVm,L 0x4181004400]
private def gk8:=D' 0 [kjp,kjo]
private abbrev dsK:=[[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(0,1),(4,-1)]],[R [(0,-13),(1,-7),(3,-20),(4,8)]]],[[R [(4,1)]],[R [(1,-7),(3,-20),(4,8)]],[R [(0,-16),(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev gNV:=[R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-12),(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)]]
private lemma runK{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(W:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(f:j=0)
 (e:KH)(u:aLx (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) e)(R:aNy)
 (P:aOV dsK (e::gNV) R=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have Q:=s.intt
 have mh:=s.low (by decide)
 have v:=s.node (by decide)
 obtain⟨d,Bk⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have b:=c.floor.first f
 unfold zz at b
 have T:0<=(a%2)/\0<=1-(a%2):=by lia
 have F:0<=a-(a%2):=by clear*-ha;lia
 have U:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-Q;lia
 have f7:0<=a:=by clear*-ha;lia
 have f9:0<=i:=by clear*-hn;lia
 have w:0<=m:=by clear*-mn;lia
 have n:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-W;lia
 have p:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by lia
 have x:0<=H+1:=by clear*-mh;lia
 have A:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;lia
 have B:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>lia
 have C:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>lia
 have q:0<=y/\0<=1-y:=by clear*-v;split_ifs at v<;>lia
 have D:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-v;split_ifs at v<;>lia
 have E:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-Bk;lia
 have G:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-Bk;lia
 have r:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have I:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-b;lia
 have J:0<=φ+1:=by clear*-b;lia
 have K:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-c f ha;by_cases k:uiu a ρ τ y t
  ·have law:=(c.law k).agX.1
   simp only[zz,XB] at law
   lia
  unfold uiu Sk at k
  lia
 have L:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c f ha;by_cases k:uiu a ρ τ y t
  ·have law:=(c.law k).first f
   simp only[zz,XB,afN,Sk] at law
   lia
  unfold uiu Sk at k
  lia
 have o:0<=τ:=by exact s.ht
 have l:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have O:=s.ht;clear*-O;unfold Ce BG;split_ifs<;>lia
 have S:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have O:=s.ht;clear*-O;unfold Ce BG;split_ifs<;>lia
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) (ds:=dsK) ?_ R (e::gNV) ?_ P
 · intro _ g;simp only[dsK,List.mem_cons,List.not_mem_nil,or_false] at g
   rcases g with rfl | rfl | rfl | rfl | rfl | rfl
   · rcases D with ⟨M,N⟩|⟨M,N⟩
     ·refine⟨_,.head _,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[M,N])
     ·refine⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[M,N])
   · rcases E with h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases G with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases K with h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases L with h|h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases l with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
 · (refine⟨u,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩<;>simp only[lA,kY])
   ·linarith only[T.1]
   ·linarith only[T.2]
   ·linarith only[F]
   ·linarith only[U.1]
   ·linarith only[U.2]
   ·linarith only[f7]
   ·linarith only[f9]
   ·linarith only[w]
   ·linarith only[n.1]
   ·linarith only[n.2]
   ·linarith only[p.1]
   ·linarith only[p.2]
   ·linarith only[x]
   ·linarith only[A]
   ·linarith only[B]
   ·linarith only[C]
   ·linarith only[q.1]
   ·linarith only[q.2]
   ·linarith only[r.1]
   ·linarith only[r.2]
   ·linarith only[I]
   ·linarith only[J]
   ·linarith only[o]
private abbrev dsL:=[[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-11),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-15),(1,-5),(3,-20),(4,40)]]],[[R [(4,1)]],[R [(1,-7),(3,-20),(4,8)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(0,-11),(1,-7),(3,-20),(4,8)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,1),(1,1),(2,-1)],R [(0,1),(4,-1)]]],[[R [(0,-3),(1,-8),(3,-20),(4,8)]],[R [(0,5),(1,8),(3,20),(4,-8)]],[R [(0,1),(4,-1)]],[R [(0,1),(4,1)]],[R [(0,8),(1,-1)]],[R [(0,-6),(1,1)]],[R [(0,5),(2,-1)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(6,1),(18,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-4),(1,-1),(3,-4),(4,8),(5,-4),(7,-4)]],[R [(0,-4),(4,8),(5,-1),(7,-4)]],[R [(0,-2),(1,-2),(3,-2),(4,8),(5,-3),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,6),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-2),(3,-2),(4,4),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev gNW:=[R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-8),(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(6,-1),(15,2)],R [(0,-1),(6,1),(15,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(18,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(6,1),(18,-2)],R [(6,-1),(18,-1),(19,2)],R [(0,-1),(6,1),(18,1),(19,-2)],R [(4,-1)]]
private lemma k2X{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=0)
 (f:KH)(B:aLx (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) f)(bt:aNy)
 (wa:aOV dsL (f::gNW) bt=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wb:=s.intt
 have mh:=s.low (by decide)
 have C:=s.node (by decide)
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have c:=b.floor.first e
 unfold zz at c
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by lia
 have f4:0<=(a%2)/\0<=1-(a%2):=by lia
 have f5:0<=a-(a%2):=by clear*-ha;lia
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-wb;lia
 have f7:0<=a:=by clear*-ha;lia
 have f8:0<=τ:=by clear*-ht;lia
 have f9:0<=i:=by clear*-hn;lia
 have D:0<=m:=by clear*-mn;lia
 have n:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;lia
 have q:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by lia
 have E:0<=H+1:=by clear*-mh;lia
 have G:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;lia
 have I:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have J:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have K:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>lia
 have r:0<=y/\0<=1-y:=by clear*-C;split_ifs at C<;>lia
 have L:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-C;split_ifs at C<;>lia
 have M:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;lia
 have N:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-Bk;lia
 have O:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-Bk;lia
 have P:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=by clear*-d pos;lia
 have Q:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;lia
 have u:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have v:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by lia
 have R:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-c;lia
 have S:0<=φ+1:=by clear*-c;lia
 have w:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by lia
 have x:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by lia
 have T:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).agX.1
   simp only[zz,XB] at law
   lia
  unfold uiu Sk at g
  lia
 have U:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).agX.2
   simp only[zz,XB] at law
   lia
  unfold uiu Sk at g
  lia
 have W:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).first e
   simp only[zz,XB,afN,Sk] at law
   lia
  unfold uiu Sk at g
  lia
 have F:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).first e
   simp only[zz,XB,afN,Sk] at law
   lia
  unfold uiu Sk at g
  lia
 have p:0<=τ:=by exact s.ht
 have wc:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold Ce BG;split_ifs<;>lia
 have l:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold Ce BG;split_ifs<;>lia
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) (ds:=dsL) ?_ bt (f::gNW) ?_ wa
 · intro _ k;simp only[dsL,List.mem_cons,List.not_mem_nil,or_false] at k
   rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases K with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases L with ⟨z,A⟩|⟨z,A⟩
     ·refine⟨_,.head _,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[z,A])
     ·refine⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[z,A])
   · rcases M with h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases N with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases O with h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases P with h|⟨z,A⟩
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·refine⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[z,A])
   · rcases Q with h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases T with h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases U with h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases W with h|h|h|h|h|h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases F with h|h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases l with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
 · (refine⟨B,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩<;>simp only[lA,kY])
   ·linarith only[f3.1]
   ·linarith only[f3.2]
   ·linarith only[f4.1]
   ·linarith only[f4.2]
   ·linarith only[f5]
   ·linarith only[f6.1]
   ·linarith only[f6.2]
   ·linarith only[f7]
   ·linarith only[f8]
   ·linarith only[f9]
   ·linarith only[D]
   ·linarith only[n.1]
   ·linarith only[n.2]
   ·linarith only[q.1]
   ·linarith only[q.2]
   ·linarith only[E]
   ·linarith only[G]
   ·linarith only[I]
   ·linarith only[J]
   ·linarith only[r.1]
   ·linarith only[r.2]
   ·linarith only[u.1]
   ·linarith only[u.2]
   ·linarith only[v.1]
   ·linarith only[v.2]
   ·linarith only[R]
   ·linarith only[S]
   ·linarith only[w.1]
   ·linarith only[w.2]
   ·linarith only[x.1]
   ·linarith only[x.2]
   ·linarith only[p]
private abbrev dsM:=[[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,4),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-3),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-5),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(1,-7),(3,-20),(4,8)]]],[[R [(1,1)],R [(20,1)]],[R [(0,1),(1,-1)],R [(0,1),(20,-1)],R [(0,-1),(20,1)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-4),(1,-1),(3,-4),(4,8),(5,-4),(7,-4)]],[R [(0,-4),(4,8),(5,-1),(7,-4)]],[R [(0,-2),(1,-2),(3,-2),(4,8),(5,-3),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,6),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-2),(3,-2),(4,4),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev gNX:=[R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,-1),(20,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)]]
private lemma runM{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=0)
 (f:KH)(v:aLx (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) f)(S:aNy)
 (Q:aOV dsM (f::gNX) S=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have R:=s.intt
 have mh:=s.mid (by decide)
 have w:=s.node (by decide)
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have c:=b.floor.first e
 unfold zz at c
 have U:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by lia
 have W:0<=(a%2)/\0<=1-(a%2):=by lia
 have f5:0<=a-(a%2):=by clear*-ha;lia
 have F:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-R;lia
 have f7:0<=a:=by clear*-ha;lia
 have f8:0<=τ:=by clear*-ht;lia
 have f9:0<=i:=by clear*-hn;lia
 have x:0<=m:=by clear*-mn;lia
 have p:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;lia
 have z:0<=H:=by clear*-mh;lia
 have A:0<=(8*a+20*ρ-8*τ):=by clear*-d;lia
 have B:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have C:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>lia
 have r:0<=y/\0<=1-y:=by clear*-w;split_ifs at w<;>lia
 have D:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-w;split_ifs at w<;>lia
 have E:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;lia
 have G:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-Bk;lia
 have I:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>lia
 have J:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>lia
 have u:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have K:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-c;lia
 have L:0<=φ+1:=by clear*-c;lia
 have M:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).agX.1
   simp only[zz,XB] at law
   lia
  unfold uiu Sk at g
  lia
 have N:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).first e
   simp only[zz,XB,afN,Sk] at law
   lia
  unfold uiu Sk at g
  lia
 have O:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).first e
   simp only[zz,XB,afN,Sk] at law
   lia
  unfold uiu Sk at g
  lia
 have q:0<=τ:=by exact s.ht
 have o:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have P:=s.ht;clear*-P;unfold Ce BG;split_ifs<;>lia
 have T:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have P:=s.ht;clear*-P;unfold Ce BG;split_ifs<;>lia
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) (ds:=dsM) ?_ S (f::gNX) ?_ Q
 · intro _ k;simp only[dsM,List.mem_cons,List.not_mem_nil,or_false] at k
   rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases D with ⟨l,n⟩|⟨l,n⟩
     ·refine⟨_,.head _,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[l,n])
     ·refine⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[l,n])
   · rcases E with h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases G with h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases I with ⟨l,n⟩|⟨l,n,h2⟩
     ·refine⟨_,.head _,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[l,n])
     ·refine⟨_,.tail _ (.head _),V ?_,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[l,n,h2])
   · rcases M with h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases N with h|h|h|h|h|h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases O with h|h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases o with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
 · (refine⟨v,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩<;>simp only[lA,kY])
   ·linarith only[U.1]
   ·linarith only[U.2]
   ·linarith only[W.1]
   ·linarith only[W.2]
   ·linarith only[f5]
   ·linarith only[F.1]
   ·linarith only[F.2]
   ·linarith only[f7]
   ·linarith only[f8]
   ·linarith only[f9]
   ·linarith only[x]
   ·linarith only[p.1]
   ·linarith only[p.2]
   ·linarith only[z]
   ·linarith only[A]
   ·linarith only[B]
   ·linarith only[C]
   ·linarith only[r.1]
   ·linarith only[r.2]
   ·linarith only[J]
   ·linarith only[u.1]
   ·linarith only[u.2]
   ·linarith only[K]
   ·linarith only[L]
   ·linarith only[q]
private abbrev dsN:=[[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-4),(1,-1),(3,-4),(4,8),(5,-4),(7,-4)]],[R [(0,-4),(4,8),(5,-1),(7,-4)]],[R [(0,-2),(1,-2),(3,-2),(4,8),(5,-3),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,6),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-2),(3,-2),(4,4),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev gNY:=[R [(10,-1)],R [(0,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(2,-1)],R [(0,16),(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,1),(1,-1)],R [(0,-1),(1,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)]]
private lemma k2Y{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(U:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(f:j=0)
 (e:KH)(v:aLx (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) e)(Q:aNy)
 (O:aOV dsN (e::gNY) Q=true):False:=by
 have ha:=s.ha
 have mn:=s.mn
 have F:=s.nn
 have P:=s.intt
 have mh:=s.mid (by decide)
 have w:=s.node (by decide)
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have c:=b.floor.first f
 unfold zz at c
 have S:0<=(a%2)/\0<=1-(a%2):=by lia
 have T:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-P;lia
 have W:0<=i:=by clear*-F;lia
 have x:0<=m:=by clear*-mn;lia
 have o:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-U;lia
 have z:0<=H:=by clear*-mh;lia
 have A:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;lia
 have B:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>lia
 have C:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>lia
 have r:0<=y/\0<=1-y:=by clear*-w;split_ifs at w<;>lia
 have D:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-w;split_ifs at w<;>lia
 have u:0<=a-1/\0<=-(a-1):=by clear*-sim;lia
 have E:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-c;lia
 have G:0<=φ+1:=by clear*-c;lia
 have I:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b f ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).agX.1
   simp only[zz,XB] at law
   lia
  unfold uiu Sk at g
  lia
 have J:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b f ha;by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).first f
   simp only[zz,XB,afN,Sk] at law
   lia
  unfold uiu Sk at g
  lia
 have p:0<=τ:=by exact s.ht
 have q:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by lia
 have R:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have M:=s.ha
  clear*-b M
  by_cases g:uiu a ρ τ y t
  ·have law:=(b.law g).agX.1
   unfold zz at law;lia
  unfold uiu Sk at g;lia
 have l:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have N:=s.ht;clear*-N;unfold Ce BG;split_ifs<;>lia
 have n:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have N:=s.ht;clear*-N;unfold Ce BG;split_ifs<;>lia
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) (ds:=dsN) ?_ Q (e::gNY) ?_ O
 · intro _ k;simp only[dsN,List.mem_cons,List.not_mem_nil,or_false] at k
   rcases k with rfl | rfl | rfl | rfl | rfl
   · rcases D with ⟨K,L⟩|⟨K,L⟩
     ·refine⟨_,.head _,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[K,L])
     ·refine⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];linarith only[K,L])
   · rcases I with h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases J with h|h|h|h|h|h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases l with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases n with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
 · (refine⟨v,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩<;>simp only[lA,kY])
   ·linarith only[S.1]
   ·linarith only[S.2]
   ·linarith only[T.1]
   ·linarith only[T.2]
   ·linarith only[W]
   ·linarith only[x]
   ·linarith only[o.1]
   ·linarith only[o.2]
   ·linarith only[z]
   ·linarith only[A]
   ·linarith only[B]
   ·linarith only[C]
   ·linarith only[r.1]
   ·linarith only[r.2]
   ·linarith only[u.1]
   ·linarith only[u.2]
   ·linarith only[E]
   ·linarith only[G]
   ·linarith only[p]
   ·linarith only[q]
private abbrev dsO:=[[[R [(4,1)]],[R [(5,1)]]],[[R [(1,-7),(3,-20),(4,8),(5,-3)]],[R [(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(0,1),(1,-8),(3,-20),(4,8)]],[R [(0,1),(4,-1)]],[R [(1,1)]]],[[R [(1,-4),(2,-4),(3,-20),(4,8),(5,4)]],[R [(1,-7),(2,3),(3,-20),(4,24),(5,-3)]],[R [(1,-5),(3,-20),(4,40),(5,-5)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(4,1),(16,-1)],R [(4,-1),(16,1)]],[R [(0,2),(4,-1)],R [(0,2),(4,-1),(14,4)],R [(0,-2),(4,1),(14,-4)],R [(0,-2),(4,1),(16,-1)],R [(0,2),(4,-1),(16,1)]],[R [(0,-1),(4,1)],R [(16,-1)],R [(16,1)]]]]
private abbrev gNZ:=[R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)]]
private lemma k2Z{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(T:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(f:j=0)
 (e:KH)(w:aLx (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) e)(S:aNy)
 (P:aOV dsO (e::gNZ) S=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have R:=s.intt
 have mh:=s.mid (by decide)
 have l:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have b:=c.floor.first f
 unfold zz at b
 have U:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by lia
 have W:0<=(a%2)/\0<=1-(a%2):=by lia
 have f5:0<=a-(a%2):=by clear*-ha;lia
 have F:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-R;lia
 have f7:0<=a:=by clear*-ha;lia
 have f8:0<=τ:=by clear*-ht;lia
 have f9:0<=i:=by clear*-hn;lia
 have A:0<=m:=by clear*-mn;lia
 have p:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-T;lia
 have r:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by lia
 have B:0<=H:=by clear*-mh;lia
 have C:0<=(8*a+20*ρ-8*τ):=by clear*-d;lia
 have D:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>lia
 have E:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>lia
 have u:0<=y/\0<=1-y:=by clear*-yl yh;lia
 have G:0<=-τ\/0<=-y:=by clear*-yu;lia
 have I:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-Bk;lia
 have J:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have z:=s.ht;clear*-d e0 z;lia
 have K:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-l;lia
 have v:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have L:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-b;lia
 have M:0<=φ+1:=by clear*-b;lia
 have N:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-c f ha;by_cases k:uiu a ρ τ y t
  ·have law:=(c.law k).agX.1
   simp only[zz,XB] at law
   lia
  unfold uiu Sk at k
  lia
 have O:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c f ha;by_cases k:uiu a ρ τ y t
  ·have law:=(c.law k).first f
   simp only[zz,XB,afN,Sk] at law
   lia
  unfold uiu Sk at k
  lia
 have q:0<=τ:=by exact s.ht
 have n:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have x:=s.ht;clear*-x;unfold Ce BG;split_ifs<;>lia
 have o:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have x:=s.ht;clear*-x;unfold Ce BG;split_ifs<;>lia
 have Q:τ%4=0/\Ce 2 τ=τ\/2<=τ/\τ%4=2/\Ce 2 τ=τ-2\/τ<2/\Ce 2 τ=0:=by have x:=s.ht;clear*-T x;unfold Ce BG;split_ifs<;>omega
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(Ce 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)<=a then (1:ℤ) else 0)]) (ds:=dsO) ?_ S (e::gNZ) ?_ P
 · intro _ g;simp only[dsO,List.mem_cons,List.not_mem_nil,or_false] at g
   rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases G with h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases I with h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases J with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases K with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases N with h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases O with h|h|h|h|h|h|h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases n with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases o with h|h|h
     ·exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     ·exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases Q with ⟨h1,h2⟩|⟨h1,h2,h3⟩|⟨h1,h2⟩
     ·refine⟨_,.head _,V ?_,V ?_,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];omega)
     ·refine⟨_,.tail _ (.head _),V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];omega)
     ·refine⟨_,.tail _ (.tail _ (.head _)),V ?_,V ?_,V ?_,trivial⟩<;>(simp only[lA,kY];omega)
 · (refine⟨w,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩<;>simp only[lA,kY])
   ·linarith only[U.1]
   ·linarith only[U.2]
   ·linarith only[W.1]
   ·linarith only[W.2]
   ·linarith only[f5]
   ·linarith only[F.1]
   ·linarith only[F.2]
   ·linarith only[f7]
   ·linarith only[f8]
   ·linarith only[f9]
   ·linarith only[A]
   ·linarith only[p.1]
   ·linarith only[p.2]
   ·linarith only[r.1]
   ·linarith only[r.2]
   ·linarith only[B]
   ·linarith only[C]
   ·linarith only[D]
   ·linarith only[E]
   ·linarith only[u.1]
   ·linarith only[u.2]
   ·linarith only[v.1]
   ·linarith only[v.2]
   ·linarith only[L]
   ·linarith only[M]
   ·linarith only[q]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
def bNS:tK:=⟨6291243,3014490,3936928,989188,56791,280376,224671⟩
open cQs cQs.aNy
private lemma iCx{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(e:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(d:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243:=by
 by_contra! f
 have c:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243):=by clear*-f;lia
 exact runK s e b d (R [(0,6291244),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only[lA,kY];linarith only[c])) (S 12 (-1) (S 17 (-1) (D' 0 [jkf,D' 2 [bc0,gNg,L 0x193e8014591733850342d32140fffc94048249ed18336d9f0503775c1038fe1b8501867a2141101010493da18121c20050560580140]]) (D' 0 [D' 1 [bc0,L 0x5c6710017cce4515622801415816005136d9f1003775c40d0257d003856b15050012f99c8503d7191003265c050049446d40],D' 2 [bc0,gNg,L 0x3f1c40141c0c9345005a354d181ac6aa0500b23e58181bda1a45122483614022a99850c6a05dc180b3a930504a04137a746860ab33a5d40]])) (D' 0 [L 0x64fa0144870804056228014012511b5016058014117cce450b6d9f1003775c40e614a10032dae85050002f99c850587fe2140,D' 3 [bc0,L 0x40610044051004800,L 0x101f008801005040,L 0x407c01fc008001400,jll,jkc,L 0x1f8e201431566fc8604e7066140180f068600c5d1dd401b86e00604903cdb18244906c5004553314412de0506045040481e6d8608602892180,SLin [(1,1),(3,1),(4,-2),(5,1)] (-2) (S 4 1 (L 0x407c01c5042141008040) (D' 4 [bc0,L 0x40610044051010800,L 0x101f00b801005040,L 0x407c01fc038001400,jjL,jkb,bc3,S 17 (-2) (S 3 0 (D' 2 [bc2,gM7,L 0x362162140311878501c8005052923745029985103b5203050b0013b89b8505b7cee1424bbb805036f9dc14010328dc60108420140]) (D' 2 [bc2,gM7,L 0x4338005044eb76a180274a58503315d500acc5e8510db67c140ddd7040fc60101421011993e801411324a64600b3921940])) (S 2 (-1) (S 6 0 (L 0x1324a6460c588a0018039a9fb500d18d1f18436d9f0503775c1021e5dc7c603c601014210105c1686143129b72060193e8014026494c8604f2ee3e180) (L 0x16cfed14010ab7a8606c45001413906b4008940314123740f06086db3e1406eeb8406376fd14278c02050600046e81e0614c9f40140b67f6850446edfa180)) (L 0x1c77d4500b5175141588a00505848dd02d7006050b6d9f1003775c40cd717d14069a1c4050001ae00c061464fa014038efa850160580140)),S 7 0 (L 0x4b18d2182162280060091095d403558fec610db67c140ddd704087d4dfb181f180405044044a712a4500f5aae81803ea6fd8601dbf96c180) (S 17 (-2) (S 3 0 (D' 2 [bc7,L 0x377ace14041d5485005725ad40132ca48610b2444d40b43eb408520b2140237509502830cad41d005bab610429059050c9e3cc540,L 0x588a005058b0a505db67c400ddd710264fa0400eeb73140b24430500137d734504d6d95142c9f40405adb2a140a435405005e65a140]) (D' 5 [L 0x2c450014112aa63502f32d01441b6cf8501bbae1001d698850727d010078c02050a001441c041064fa014217db7c4601c0b2a140,S 13 2 gNM (S 12 0 (D' 2 [bc5,L 0x377ace14041d5485005725ad40132ca48610b2444d40b43eb408520b2140237509502830cad41d005bab61042905905189e3cc540,L 0x588a001823c006c501377d9142702ca8500db67c140ddd704009f8cb141193e80503c60101421010620e0104327d00513816541409bbec85013d961540]) (S 4 6 (L 0x1099e00604954bfd4011b30e06046083d5182292374502998510212eee05025a8ca1401e7d08507001662a0410977701453041ea8601769ea140) (D' 2 [bc0,L 0x377ace14041d5485005725ad40132ca48610b2444d40b43eb408520b2140237509502830cad41d005bab610429059051c9e3cc540,L 0x1b603754012ba34045e78614411241b501154cd001154f4505f8e21004b78145094012a918413f1c41061826655005e60f140]))),L 0x34ef6a14012f53d960171e84e184db67c0500ddd70142464138504f1804018140105031b21448c8270501eb8c814123209c5012d3896180])) (S 6 0 (L 0x197446460c588a0018039a9fb500d18d1f18436d9f0503775c1021e5dc7c603c601014210105c1686143129b72060593e8014032e88c8600f2ee3e180) (L 0x236f2d14010ab7a8606c45001413906b4008940314123740f06086db3e1406eeb8406376fd14278c02050600046e81e0618c9f4014011b796860046edfa180)))])) (L 0x327d0050b09bb5142b114005021388d00b02c0050464b6dc1821b6cf8501bbae103225b14501599431418000c96db8182327d005034d3f5140)]])) (by decide+kernel)
private lemma iCy{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(e:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(d:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490:=by
 by_contra! f
 have c:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490):=by clear*-f;lia
 exact k2X s e b d (R [(0,3014491),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only[lA,kY];linarith only[c])) (S 3 (-1) (D' 5 [S 12 (-1) (S 1 1 (L 0x802450401006000) (S 6 0 gNy (D' 1 [S 11 0 (L 0x1008404100c800) (S 18 0 jjO (S 19 0 (L 0x108c4031000800) (S 1 2 (L 0x64fa0420588a014158caa410db67d00ddd730841e35944f18044044014e07040883c6b140e5cb6400587a61401e30085087e436940) (S 17 0 jkq (S 15 0 (L 0x115af814025e1d706086ceb2a183f37b805048852ce18425b5d5502620f500234d6b86084bc3ae181a6082c50ec011c639650ecb51c1453f231106012f0eb8180) (S 19 1 jkF (SLin [(1,2),(3,5),(4,-2)] (-1) (S 7 1 (S 3 (-3) (D' 4 [D' 6 [L 0x400c400,L 0x806450408001c00,L 0x102c400,L 0x106c400,L 0x10021000400,L 0x806450401001c00,L 0x193e810621c20400587a61403e820658ca50436d9f403775cc5f180440c4014e0704432895d00],L 0x40116018080b3a0518c05f2a180244bbd861b447b8d4034dc3b510df0d641801c836450cf4411f39a4244059d01843a6b36860053f4f8180]) (S 1 4 (S 11 1 jjR (L 0x68c3ec181d187d8506dc148147281e8806045114ef184636b0350064856d4213a4bc46106d6e1d1811d105e7302943285a91c603589e10416e0a40604d187d81833db8c00600dadc3a180)) (L 0x201c4015000800))) (S 17 1 (S 3 (-3) jkR (L 0xca1fa05166bc601413516b05105ffd6540610e1409943f414269a81c50dc0115811650d592bc140ffe5f8514650fd01822c2d60507f29e2140)) (D' 4 [L 0x150df614311fc0806044791e01842c9113502d0fad05c4383450f4018a7ca40ce328e14098cdf8521482c8140a86fb0500ca1fa140,L 0x2a3281061b0f035014e75f541eaee041044906d40455334112de0514450190aa3d543da02c410540601401519405005f6ca140]))) (L 0x193e810621c204005246d0014d9655045816014436d9f403775cc5f180440c40614d57d51c4e070140)))))))),D' 3 [bc0,D' 2 [bc3,L 0xb7052051e3f33a1401f21b986198dac0d4019215b512e3bd2940fcc92a50c74404dc29c8610f4be81412bfa1a5027e9f8140,L 0xfc7100520dd59001813f95d776122483614022a998510e7a63940221d71260ca040187dfd861151940141a92901500b601f540,L 0xe33280520c7368018024961400c631801847b6a5c5007cc8f144df0b35500501556d83241152fd201419463f45006389ad40],L 0x520b2051d92da1001197518618b2444d40b43eb41710e0d143d000afc9721801afc1a505414c1011b6da05051e478140]]))) (L 0x40e1004800),L 0x8ad7c0518b9ab0140159075860237bea1407cfcd7502b3bc1044b6baa5004c41e94414c10586105840162004c604766a84180]) (D' 1 [L 0x193e8051a1c20101588a0050235475005816005136d9f1003775c404641421423c6010511000d57cbc506b77de140,D' 5 [S 13 0 (L 0x40f1004800) (D' 10 [L 0x4102000400,L 0x4071004407100c800,L 0xc02a004010045040,L 0x3009f0020001005400,jlj,jjV,D' 9 [L 0x4102004400,L 0x40710044071010800,L 0xc02a004010085040,jk1,jli,jjJ,L 0x8814f54216228050458160143b20a2400db67d00ddd7310b888d00c35e140c4003d676350c590511401dd1bd50193e8100,L 0x8b3cc54216228050458160143cb48a400db67d00ddd7311b4f9d008441d40c4003c9d6f50c65a451401e9bb150064fa100,L 0x6baea54216228050458160143664ea400db67d00ddd7312e3e7d003886540c4004614df50f32751001b73e150064fa100,L 0x1aeba9508588a014117996850d993a90036d9f403775cc3193e840348e1d001f47d40c4004614df50f3275100152441500c9f4100,L 0x1aeba9508588a014117996850d993a90036d9f403775cc3193e840348e1d001f47d40c4004614df50f3275100184c11500c9f4100,L 0x22cf31508588a014117996850ff71690036d9f403775cc3193e8400860bd00cffd540c4003b098750c7ee2d140202f99500c9f4100,L 0x22cf31508588a014117996850ff71690036d9f403775cc3193e8400860bd00cffd540c4003b098750c7ee2d140235769500c9f4100],S 3 0 (D' 3 [gNS,D' 7 [gNR,gM9,gNA,gNt,gNr,gNc,D' 9 [gNQ,jkH,L 0xd02a004410045040,L 0x3409f0020041005400,jlh,jjI,L 0x2409bd9426eac80505b86e014331dee450044906d40455334152de051435003668ac94363bdc850971119007b25765007e388140,L 0x1c26359426eac80505b86e014331dee450044906d40455334152de0514350016da8c94363bdc850b69f39005b9756501f8e2100,L 0x32f3681422ae2d80604aaaaa01833a0e98501a91905401add09511fef99001cbec9660c7c44741d3050a30a6f940dc4c68500c3a46140,L 0xcbcda0508ab8b601812db939860ce83a61406a46415006b74254330e918500e393f94019b037e60c7c44741d3050a30a6f94018a8085018748c140,L 0xcbcda0508ab8b601812db939860ce83a61406a46415006b74254330e918500e393f94019b037e60c7c44741d3050a30a6f9407a7a385018748c140,L 0x9b324e509bab2014175ff0850d2c75914011241b501154cd037e3884052de0514350039907c943963ac85090c179008e1456503f1c4100,L 0x9b324e509bab2014175ff0850d2c75914011241b501154cd037e3884052de0514350039907c943963ac85090c179009ddb66503f1c4100],SLin [(1,2),(3,5),(4,-2)] 0 gNv (S 1 2 gNu (S 6 1 gNw (D' 0 [L 0x655c114116228050b87f0c436d9f403775cc215238450bc6011031000f940e94464fa040d720b9012a4708503b3ff100,L 0x6cca785146a3082181afb1d8060abb2ea01841b361e1601b836a544a91486501b4f55d9837f114ad2d7a181248b4de611159196180,L 0xbd0d80522626321401e61d6500f7bde01849a44f35009bfb2d447f5b3250089f7609832d1157bc68141b85292510d2ddee180])))],S 11 0 gNd (S 17 (-1) (D' 7 [gNP,gNk,gNj,gNi,gNe,dSR,gNG,S 4 2 gNf (S 13 1 dST (L 0x43380404588a01423c6e040e2b4490036d9f403775cc5a2c43079d50101101593e810148fa840073aa014216fd640045689140))]) dtM)]) (S 7 1 (L 0xa09fbc507cdee0142f23c8051096d755409883d40447dfa142a6082c512c037aa2a406df5471402dfbfdc601c9a4f140) (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x1d845d0116228050864cc5d4436d9f403775cc113d5d3504cb65d00f18044104031e7430593e810058d81050596cb900) (S 4 2 (L 0x7f46601821b200ae6113b65254013ee5150921f7494115b285c6105c432c94b4505e412c9404cea67e600608ab94090fba4500db8d8d180) (S 13 1 (L 0x4161000800) (D' 0 [L 0x4162000400,S 13 2 dST (S 12 0 (D' 3 [bc5,L 0xacb00850572c1e01825c3708061396c275403a0f45511ea6e9940378ad6660d0c4513a0c68605b329e1431f77ff86084dc25f980,L 0x219c00506c4500142fb54c401222211426deaa85006db3e1406eeb841194a131401397d450e005327d0051b6f554140911108500a076b540]) (S 17 (-5) (D' 7 [bc2,L 0x40710044071034800,L 0xc02c4078010c5040,L 0x3009f004407800d400,gk7,jjU,L 0x4252000400,D' 3 [bc7,L 0xc1ade0182302c080611dff2f5401e5465511eabde140195991460c8c457504625059f79f94376afb8509596011402b2c025029bf86140,L 0x135e30018217a9254612ffeb2140308708510d35038184381059a16b1413aa804504585ac018519dce0508a8e4d6180151c9ac60356a1ad40]]) (L 0x305a1c501370a71419af18050a689a0141172624c6085ffd6540610e1411728b5140d054840dc03afdc6404b0b581472e4c49860182d0e140))),L 0x129dac513c8f2014425b5d5502620f50429fe04501f028a143b00cacaab94129d30c5029ede71401b98d450fcdee0140]))))),S 3 0 (D' 3 [gNS,D' 7 [gNR,gM9,gNA,gNt,gNr,gNc,L 0x9b324e509bab2014175ff0850d2c75914011241b501154cd037e3884052de0514350039907c943963ac8503f1c41014305e402776d9940,SLin [(1,2),(3,5),(4,-2)] 0 gNv (S 1 2 gNu (S 6 1 gNw (D' 0 [L 0x4c1d9141162280509027310436d9f403775cc211fbb450bc6011031000c6c3e944327d040e3bff901271f38503b3ff100,L 0x4f7841411a48f80608689a201844122cd50041dbd54511ec84c60c4c453bf470500d2db61405c4ba25088cf289403bf470501d536a140,L 0x510681415c44c05136d9f1003775c40d0bb0100bb8f7400c29c6543400cf0ce501c9f40407c73dd03441c040111218140])))],S 11 0 gNd (S 17 (-1) (D' 7 [gNP,gNk,gNj,gNi,gNe,dSR,gNG,S 4 2 gNf (S 13 1 dST (L 0x588a0142141d440d8a0190036d9f403775cc3193e840fc601101100620e0c3327d04004553d140595e540078c021425d72a4031403100))]) dtM)]) (S 19 (-1) (SLin [(4,4),(5,-1),(6,1)] 7 (L 0x96f40d41f37b805084bcbb8d8425b5d5502620f5011168677604f3c98d40a6082c512c0315a8a4048ad7c1403f317886055cbb5940) (SLin [(1,2),(3,5),(4,-2)] 0 (S 4 2 (L 0x20394021000800) (S 13 1 gNK (D' 0 [L 0x4172000400,S 13 2 bc9 (S 12 0 (D' 3 [bc5,jkX,kjq]) (S 7 3 kjx (S 17 (-5) (D' 7 [bc7,L 0x4071004407103c800,L 0xc02c408801105040,L 0x3009f0044088011400,dSW,jjT,gNF,S 19 (-3) (SLin [(4,4),(5,-1),(6,1)] 25 jjD (D' 8 [kjw,L 0x40710044071048800,kju,jjC,bc0,jj5,jk5,S 13 3 kjs (D' 11 [dSS,S 13 4 (L 0x4231000800) (S 3 3 (D' 3 [bc5,L 0x81570350005000800,kjr]) (S 12 1 (L 0x4271000800) (SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1059000) (S 7 7 (L 0x868790142678050929fbf944a48dd400a66150386e7e400655cc94013f0da50cc0510dcfc5490e44f14129a268503b2c6100) (S 6 0 (L 0x588a014218245e510db67d00ddd730c87b7900222c64033d4f90310050ebf9169c42044dff314064fa04010f6f100) (L 0x876d1011622805084f9a894436d9f403775cc221ede40bc601103101486bd9128759c40445935940219b4401962c900)))))),L 0x468821414c0c790612f234a5402fa93150d664410133e28dc60cdc416e71d050442e13b981b3220400b322108144b7206192bf1de180])])) (SLin [(4,4),(5,-1),(6,1)] 26 kjt (S 1 0 (L 0xfc57741811f8aee861913566f581468df806084e543f584aed6ad500b0c75542329c783604c072331843310f5db9c941a0ee70531f8aee818010a70be601eebbadd80) (D' 3 [kjv,L 0x100a1000400,D' 11 [jkv,L 0x1005180181200a30061932f65a1818bb9c8061c568feed805785d350898667e1811fa2920600fe941d1836510cbd5a694113eb51063200a300182193a4626014cec42180,L 0xdd5f361811babe6c6285597ef98010b87a24712ed10359802f5600660d242e41403387fda8710da885ac5ec20608b3c9181896eaf9b06008d1d57181eafd61b6012e472401c0]])))]) (S 6 0 jjA (L 0x2a0cd71401395c50607cdee014249de2c504a84e3718225b5d5502620f502a85e5450a9820b143b00ee4a690a54271b860115af814015066b8600542f2a180))))),SLin [(1,1),(3,1),(4,-2),(5,1)] (-6) (D' 3 [jk2,L 0x510681415e65a05136d9f1003775c40d93e8100ea62b400b6e79543400488381012f6e540727d0106444860507fa52d00,L 0x7e20f3184b2444c500b43eb1434e0590500c4383418434106c0a9514148f3c45069059014280b2040d1fc080180907964502ce9fc540]) (L 0x2cb4a45111b30e143f442040292375002998540d2eee1002d480c510c032972e4065ddc100b905ec5107a210140426780500b9353140)]))) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 17 (-2) (D' 7 [jjG,L 0x40710044071028800,jjB,jjH,bc2,jkG,bc3,D' 0 [jkZ,L 0x57dd79402b223045e65a14436d9f403775cc3193e8407c601103100620e0c3327d040327d0c212b7cc50d251f900,L 0x23b05d6184153647d6015728954367f6d850575926318363105a3a6214111c42f66044e195c180d0af0c505a1df01402b1ea1c60e23d5e0180]]) eVj) (L 0x21d689011622805085e65a14436d9f403775cc3193e84036f5e90015a8a40c405327d0400c281b14275a224023f76900)))) (D' 4 [D' 3 [gNQ,L 0x2a7fae14154ff5c51b3ed1b941c73680509539679441eda97501f323d02714be2507f0c490078151250e4051c6650500717ba5180153fd70607e188100,L 0x29add2141535ba451b32ae49419af18050a470890417ff59501843850271fe1e5045a6f3940530c4e50dc051616b050069836b18014d6e90605f0c4100],L 0x29add2141535ba451b32ae49419af18050a470890417ff59501843850271fe1e5045a6f3940530c4e50dc051616b050069836b18014d6e90601f0c4100]))]),D' 7 [bc3,L 0x801101c4021000800,L 0x102300b801045040,L 0x408c027c018005400,jla,jj8,L 0xa416405162df8714110826106004dd6bc1807513b5515648899401687d6504fe0a51421887068610684423c8f0060309657140,D' 10 [bc5,L 0x801101c4021004800,L 0x102300b801085040,L 0x408c027c018009400,jk9,jj7,L 0xa416405162df8714110826106004dd6bc1807513b5515648899401687d6504fe0a51421887068610684423c8f0060709657140,S 18 (-1) (D' 8 [bc7,L 0x801101c402100c800,L 0x102300b801105040,L 0x408c027c018011400,jk8,jj6,L 0x4242000400,S 3 0 jkl (L 0x19350050550f1a140309298500676a55451491ba5014cc29011ef3805096a40614460121084014125ddc0508790c7140)]) (L 0x1e431c519c272a9418fee2050348e78140477725514db67c140ddd704047598100f218e407c601014410110544d9c98164fa00500f218e140),S 4 1 (L 0x23fb8900d239e4012e0310536d9f403775cc18309c40464fa100f180441040188383085e65a141327d040204cd900) (S 3 0 (L 0x8fee2140348e785005ba72d45db67c400ddd7101759830593e81003c6010511001220e040979968141c9f4040543007140) (D' 0 [L 0xb11401417eeb1415b6cf9001bbae40471b1c141327d040078c021442004441c1022f32d050593e81011e1c0c5007a9a100,L 0x588a01414b80c400e3c050436d9f403775cc14a19b40464fa100f1804410401883830850299d41327d0409441a100,L 0x135f8500510684012e031008309c410db67d00ddd730c64fa100f1804410401883830bda33101327d040b0e8dd00]))]]]])) (by decide+kernel)
private lemma iCz{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(e:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(d:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 by_contra! f
 have c:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear*-f;lia
 exact runM s e b d (R [(0,1),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624),(20,-280376)]) (V (by simp only[lA,kY];linarith only[c])) (D' 3 [S 7 (-1) (S 17 (-1) (D' 0 [jkp,D' 1 [bc0,jlp,L 0x1482c814711fc080600944e614016d3dc8608b2444d40b43eb41310e0d144d000de776140a9e61c5086db681408593c850069486140,L 0x504df02ca04014104400]]) (D' 0 [L 0x193e810616228050123ea100160580508db67d00ddd7313c601104100111ce10012e16450727d0100433804030166100,L 0x41cd3c50ce572f142588a0050040ddf54058160050b6d9f1003775c410f180414440004473814063db34500a23af140839a7850443380140])) (D' 0 [L 0x21c20404588a01404e0704005816014236d9f403775cc4f180441040044738403c60110064fa0404587a6140,D' 1 [bc0,S 13 0 (L 0x4111004800) (D' 6 [L 0x4122000400,L 0x4051004409100c800,L 0x101b00c801085040,L 0x406c02fc008009400,jln,jj1,L 0xb806a141141bb85016a43214117e26850844906d40455334112de05144500055906140172df45007e388142158e46504e2392140,S 7 1 (S 6 0 (L 0x40510044091014800) (L 0x14cbd014216228050d6103a14036d9f403775cc2104fb0507c601104100111ce1004315b450c5b5d100b081d050113eec1403eac10500827d8140)) (S 3 0 gNs (S 6 0 gNx (SLin [(1,2),(3,5),(4,-2)] 0 (S 4 2 (L 0x20454011000800) (S 13 1 bc9 (L 0x2fd40405099e0144ef4b8402923750029985407cc451022d480c510c00cd5a841042108141951a040267501029686040477a5c140))) (L 0x7e3f0404587a61403e8210db67d00ddd730a8004101f18044104004473840344a91033015c40993e8101140020501df14100)))),S 7 0 (L 0x19a3fc1426eac80506abb7c141fb5c0850044906d404553340dc47241404b7814511400156418500b7351143d12884007dae04180e23920500693908180) (S 3 0 gNs (S 6 0 gNx (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x15188e504588a014536d9f403775cc11e5fc400413ec141f1804410400447384105b5d10264fa040113eec14027845e501b93f900) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 4 2 (L 0x406c02c5048141008040) (S 13 1 bc4 (D' 7 [eVl,S 13 2 eVk (L 0xbbcb1011622805085075101262cc400db67d00ddd730878df101f1804410400447384112e03101327d0409bbb21042ad9c4013166100),L 0x4473840a79d5100e1a8304c95410236d9f403775cc11e37c40bc60110410152e03101327d0408870810010bb040ed661100]))) (L 0x70bf94506133c01451491ba5014cc29022aac6c5056a406144600066ad41407e89b450c5974954225ddc0504789c91403731b450227b67140)))))]),L 0x47f0201802b63385005693ba1822c9113502d0fad04c43834513400379dd8502c0d6f140520b205006db681402099c85005009e140,L 0x9568e01806fa95850094a5201825c8fc55005d96b544197886c6106c407382e850056e041180aa65e0500e3dd81402b14f85005009e140]]),S 6 0 (L 0x403101c4081000800) (D' 0 [D' 2 [bc0,S 3 (-1) (S 6 1 jkh (S 2 0 (S 11 1 jkJ (S 6 2 (L 0x193e8105368cc404588a014117522c508db67d00ddd730c532b1018eae84058b47101100111ce104161e98501381c103c5a38400a656100) (L 0x193e810667ba30056eb194113e960508db67d00ddd73088708102c53b4404b114101100111ce10415b6de501381c103588a04010e10100))) (L 0x64fa0418adea900136ad6510db67d00ddd730887081012c45040314ed103100111ce1041366ee501381c101438404004fa58140))) (L 0x2c2d6051e6bc6014140427e5085ffd6540610e14096790094269a81c50dc001df28850acf2011404b1f225036a3861401a2c125027d2f6140)],D' 1 [bc0,D' 5 [bc3,bc2,L 0x1047002801045040,L 0x411c007c008005400,jlg,jj4,S 13 0 dSU (S 10 0 (L 0x10ce0101c0598402873a1013c6e0408db67d00ddd7310b7e0c4100111ce101e474840d23ea10064fa0407ba83100) (S 3 0 (L 0x43380141124248501191ee141317430b6d9f1003775c410ababd14011751c50d000111ce051457e48d40193e805092a48f140) (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x9214c404588a014212b0ec508db67d00ddd7313c601104100111ce101e47484013b73102d52530193e81024a923c5013b73100) (S 7 1 (L 0x11f63c504588a01426fb80408db67d00ddd7308f9c9102f180440c40044738414b22dd0017f9805084783d1407ce4840046a78140) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-2) (S 4 2 (L 0x40110144021000800) (S 13 1 bc8 (L 0x17db2c5044267801822802bc5053b7301402923745029985104b520305130003356a05076778103380fd1500c4b2b1441a8ed450a76e60140))) (L 0x1612f6504b114014250686409b6cf9001bbae409a5019016234a4006032f9432002239c10581c1d4134a03100c9f40400837cf140)))))),S 13 0 dSU (S 10 0 (S 11 0 gNC (L 0x433804070166100a1ce8404f1b810236d9f403775cc46d90a40a0fbe901100111ce101418f440d23ea100193e840841f7d140)) (S 3 0 (L 0x219c010162ac84009868e140589d30db6cf9001bbae410703d2140220c040c80088e70416c0b0100327d0408b2c41140) (S 17 (-1) (D' 4 [c5O,dSW,eVi,c5Q,bc6,eVh,dSS,S 4 2 c5P (S 13 1 bc4 (L 0x43380404588a01423c6e0405984310036d9f403775cc4f180441040044738405063d10348fa840064fa1053bbdc4033086100))]) (L 0xb4060407dcf8102162280506411d10236d9f403775cc4d2e2c4007a76103100111ce1053404340064fa102ef3844005a030140)))),S 4 1 (L 0x45d844004713f1411fb88408db67d00ddd730a20e0c1f180441040044738404f86110011070409381c100193e84014875100) (S 17 (-1) (D' 4 [bc3,gk7,L 0x1047005801045040,L 0x411c007c038005400,jlf,L 0x411c0005044301045040,L 0x41f2000400,L 0x13c30014097e004136d9f1003775c4093b4b1013c6010511000111ce0504850451409da584005b73614114ca3550193e810133524850066a49140]) (L 0x19a92450459df5141fed70401d38641411438545085246e9405330a4116a406144600066ad41415f31840c6fe8ad4097770404cd492140)),L 0x18bb4413170690145d384009f9f214174794409b6cf9001bbae40e3e0801e300851080088e704095df5902933194016271900,L 0x25288412fbb9e141d32380500c9c3e01819078ec50a76ca494027dca2510ad942e1842e1031330414157ce185023ff87142d921055023ff87140,S 13 0 dSU (S 10 0 (S 11 0 gNC (L 0x10ce0101c0598402873a1013c6e0408db67d00ddd73116f6d1028b78c40440044738408c9f410248fa8400c9f4101a2c430045bc6140)) (S 3 0 (L 0xa7e60406fcaa1004c9758504d651102db67c400ddd710364fa0400b84b1140e4d4c40d000111ce05145b0c5d40c9f4040969653140) (S 17 (-1) (D' 4 [c5O,dSW,eVi,c5Q,bc6,eVh,dSS,S 4 2 c5P (S 13 1 bc4 (L 0xe42f1011622805091a691017f4f4400db67d00ddd730e8b10c0f180441040044738408789210248fa8400c9f4105227f4403fa7a100))]) (L 0x30295101ea9ec408588a0141b6250408db67d00ddd730c64fa100a065c401446a103100111ce10530dc6400c9f4102121b545006052a140)))),S 13 0 dSU (S 11 0 (S 3 0 jka (S 17 (-1) (D' 4 [c5O,dSW,eVi,c5Q,bc6,eVh,dSS,S 4 2 c5P (S 13 1 bc4 (D' 7 [eVl,S 13 2 eVk (S 7 3 (L 0x299c810142678050af1621011bfe1850292375002998540eeff0c02d480c510c00cd5a840bffe1102dc1bd40045ddf14837fc3050040006140) (L 0x11833d8601e32a101219bfc508b2444d40b43eb41310e0d144d000de77614135b19c501260b10016d574504fcab85404982c425236b2140)),L 0xa74e04186a0e114010f488507abb810211241b501154cd01da02c4092de05144500055906142a8ca04085f6ca140a8ca041d0cd1d140]))]) (L 0x64fa04069d9b101ea9ec408588a014183a80408db67d00ddd73121c9d1006a59040c40044738414dcb0103bcbb440086306140))) (L 0x42ec101111218501441a10132550408db67d00ddd73110a99902aed9e4044004473840478df100327d04092e03100327d0404576cf140))],L 0x193e8107162280500673a9001fd012508db67d00ddd7310d0e1900bd47e40c4004473840c87081001e19c8500d0e1900,L 0x7e3881476eac80500431289406e1b8050844906d40455334105b62a940349f6a50d40015641850ea3281008518c8501e763900]])]) (by decide+kernel)
private lemma iCA{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(e:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(d:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928:=by
 by_contra! f
 have c:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928):=by clear*-f;lia
 exact k2Y s e b d (R [(0,-3936927),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only[lA,kY];linarith only[c])) (S 6 0 (L 0x401100c405100c800) (D' 0 [L 0x193e810137344410588a01404e0704004a48f14236d9f403775cc037344407c6011011001b9a210015724400587a6140,S 13 0 (L 0x40a1000800) (S 17 (-1) (D' 1 [L 0x40a2004400,bc7,L 0xc01040c801085040,L 0x3004102fc008009400,L 0x10384014008400,jk4,L 0x64fa014188bcfc5076dd49142588a00502072ad00581600504450a10180db67c400ddd71023c601050500322850806078f969140,D' 2 [jkk,L 0x1014400,jkE,L 0x3004102fc00800d400,jjN,jk3,S 3 1 bc1 (D' 3 [L 0x28a3d850219c01012c4500504c61f5002c0b00509b6cf9001bbae40878c02141201b27d010078887c5006ff32140,S 13 2 dSV (L 0xf25810143380404588a014148fa8400581601413e17c400db67d00ddd730bc601101101993e810163b6c401f0be100),L 0x9f0f8418ad8610096b17400b02c01426db3e4006eeb9021e3008504801189f8410ab921004056c400a63ba140]),S 3 1 bc1 (D' 3 [L 0x35431850219c01012c4500504ace0d002c0b00509b6cf9001bbae40878c021412018c9f4100806c045007c926140,S 13 2 dSV (L 0x3c960c043380404588a014148fa84005816014157564400db67d00ddd730bc601101101864fa1014a784402bab2100),L 0x219c0050b0b36103117c2850093db7540b02c005086db3e1406eeb8409e300814180190e10100181bbc5027e5f6140]),S 3 1 bc1 (L 0xa6ca614251d0d8501ae4a100e075140157d48142db67c400ddd7100220e0404f18041414001107010564fa0401b642b140),L 0x1723bc509dac2c140e1e504007cc115408421005085246e9405330a4096a40614160004bbb8140204ac450a637521404c6ea45004bbb8140,S 3 1 bc1 (L 0x7031a14010ce00504d5aa2140231f785039b12d0058160050b6d9f1003775c408f1804141400327d0105c9f4040164379140),S 3 1 bc1 (D' 3 [L 0xbbcde14086700404b114014124e89400b02c01426db3e4006eeb9021e300850480064fa041593e8100884f8c5008931a140,S 13 2 dSV (L 0x23578404a7e610116228050523ea100179968505c25310036d9f403775cc1193e8403c6011011018c9f41013139c40384a6100),L 0x86700142922830c41b8614024d51b502c0b001421b6cf8501bbae10278c020506000870804161c201001abee45028297a140]),S 3 1 bc1 (D' 3 [L 0x10789614021760404b1140141baa1300b02c01426db3e4006eeb9021e300850480064fa041593e8100ae2d4c500ee2ba140,S 13 2 dSV (S 17 (-4) (S 4 6 jkj (S 13 3 gNO (D' 4 [gNN,S 13 4 gNL (L 0xd90030c588a01414b80c4005c44c1414736c400db67d00ddd730442ec100f180440440011070414c9f41069cfc30239b6100),L 0x17bc01041db0c450084215140a178505085ffd6540610e1405d47410069a81c505c0077310414585ac1445c214405f502f140]))) (L 0x188dcd1433cd29c5057c17914184cf005045d9c7d408d9870506ee1e41401491ba5014cc2901977704016a40614160184bbb81421770f2060311b9a140)),L 0x1d0ac1062b6184025ac5d002c0b00509b6cf9001bbae40878c021412000ab92100189f8410ab921004056c400a63ba140])]]) (L 0xab190450864fa014075ce1c506ef9c1142588a005026c24d0058160050786ad0140db67c400ddd71023c60105050031c35680600622bc2180))])) (by decide+kernel)
private lemma iCB{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(e:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(d:j=0):
 0<=319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0:=by
 by_contra! f
 have c:0<=-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((Ce 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0):=by clear*-f;lia
 exact k2Z s e b d (R [(0,1),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only[lA,kY];linarith only[c])) (S 7 (-1) (S 17 (-1) jlq (S 6 0 (L 0x374c7c50c428ff141588a0050042f7b5409795f85136d9f1003775c40cfdffe1401e52145007837f14340007837f1406e98f8501fbffc140) (D' 2 [SLin [(1,1),(3,1),(4,-2),(5,1)] 1 (S 5 0 (D' 1 [D' 3 [L 0x1fb9085045e4dd143588a0050440a5104db67c400ddd7102141bb85076b861002eb1f850d00067a88401ba63e14028377051042f7b540,L 0x9777014684cf00504b8c5bd441491ba5014cc2902b4ba945096a40614360085a5d4a181e90750500e71ac140950634007e640540,L 0x3f1c40146375640060765f9d048920d85008aa66142363441960896f02818328109b1a20c980a76b4250105707518088ccf05053fbfbd40],L 0x39abd91446ef784005c56c218158e2d4510e91e3d40ebb474124c45c1406d86d450c44407b65c45007357b2183c2d1445011d7aad40]) (D' 0 [jk0,bc0])) (S 17 0 bc8 (S 12 (-1) (S 1 3 (L 0x1807cc1425e0310508588a0141160580510db67d00ddd73020eb3a144f180440c40059cf905084850c1c03e60504e6b14140) (S 11 1 gND (D' 1 [SLin [(1,1),(3,1),(4,-2),(5,1)] 3 (D' 3 [L 0x43d7f80614af8530180c21194060593d3d318424da6d46025431d1444b7b3f86015b1bae183ac111e4c2f7184c6bec850487c62b580,L 0x105e870186e5a5f006044b971a2dc4239151a6023f65a945354bf986059d34c0181a610f89e9e144ce9a60060043d1a1d8066dcc60600628476580,L 0x296a8a018624509a0070490841801c459fd8dc6005afd2f185dfde794606b15fbf1811a420d64e81b184158afdf870052917258081b0618600628476580]) (S 17 1 (L 0x4211000800) (S 1 6 (L 0x1753041428de764509bab201416e1b8051044906d40455334009ab621444b781450d4003dbdf05204edff141ba98205009109d140) (D' 0 [L 0x64fa040f13bd1021622805045816014436d9f403775cc5f180440c403121431533971024ce5c400587a6140,D' 3 [L 0x5f74540616329c94180c222ab060698003318433da04e60346d4f944784ae38601b00164183f212467ba621807930bdc60ca71323580,L 0x25ddc051a133c01419d036b5105246e9405330a4156a406143600f2edb10583bbb408421cd14024ecdc50212de500,L 0x4bbb805184267801811084200610a48dd140a6614416d480c143c00cb34675455682a408792a554020605b50212de500]]))),L 0x5eaa605144649fa18032dd98504b0328144336c515033fe650453041c5023d908143f0107e978142b844a45051e45e140]))) (L 0x9127605085c8f9018159fa8850068c7be1811fa7e806049d09ec1824ed9495004fb9454515b285c60c5c433bd16c5004467701801224ec06013a13d8180))),D' 0 [bc0,D' 3 [L 0x1fb9085045e4dd143588a0050440a5104db67c400ddd7102141bb85076b861002eb1f850d00067a88401ba63e14028377050842f7b540,L 0x6b49a05185e12a01802761345007e3c0d1843a478f503aed1d042b863c503544821431110c5016ea1805eb494500ae18f140,L 0xdce2e0518c1ade01807f2914500c0b02018477fcbd500795195448292b4500636d761832310c9aa62e1808fc6cc500ae18f140]],L 0x374c7c508fea7f142588a0050042f7b5404748005136d9f1003775c408433801413c60105110001e0dfc501ba63e140219c00501b96fd140]))) (D' 1 [D' 2 [S 1 0 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x504bc028401141048040,eVg,L 0x404bc02840110105000,L 0x404bc0284014005000,jj9,jkg,bc3,S 3 0 jkS (D' 5 [gNq,gNz,gNm,gNB,jkB,jjS,bc2,S 7 1 (D' 0 [gNo,L 0x9af180506689a014417ff59501843850469a81c511c02c253c4017c6f8143112722c602958991407935045025a761140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 jko (S 13 1 bc9 (D' 6 [gNJ,L 0x43380404588a0142160580510db67d00ddd7313affd100581030c40248fa84004a25514464fa0416873a100,L 0x4e12a850591e460184fa4257500fd093d446728040111d9a9183491048d3a414013e49b4614c065c14019c9b306118070f6180]))) gk8) (L 0x5db7f850043d221416e1b8051044906d4045533410a261914022dfb050d4032eecc4512a3281001501805017db28140)),D' 0 [gNp,SLin [(4,4),(5,-1),(6,1)] 6 (L 0x26bc60141cf54655105ffd6540610e14065f6ae541352de5501a6a071447009756710421ff660600585ac14026690550151146940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 jj2 (S 17 (-2) (S 4 2 jkn (S 13 1 bc8 (D' 6 [gNI,S 13 2 gNH (S 3 2 (L 0x200e100200d101005040) (D' 7 [L 0x220e0c01622805085e65a14436d9f403775cc1c5bd440464fa100f180441040213f78414c9f4109456b905005ad0e140,S 13 4 eVj (L 0x1622805085e65a1437654300db67d00ddd730c64fa100f18044104012d6830122a9100f3b64410c9f410a49a14403b2a0c0),L 0x51476ca1c4317ea7960320b4054372e4a850194bb8140d397cbc60f9c417c2968500f7b799185e5c95050cf991b01831732ed86084fe48601c0])),L 0x4210805129237500299854136c351001f973850cc0121c20403214c100b94b44204bbb8141bb8205099e0140]))) gNn)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 gNl (L 0x21c20400587a61403e82045816014436d9f403775cc4e0214400457c103100f80851071381c050593e8100)) (L 0x2eace100a77484045e65a14436d9f403775cc3193e8403c601104100c45bd8144327d0400b605101123354500d813100)))]])]) bc4) (D' 0 [L 0x6eac80505b86e014411241b501154cd04339cec5005f6ca14350007e38814117db28500e7c53140a8ca040176dfe140,L 0x588a0050560580144db67c400ddd71042ba22350042f7b543400064fa014110bded50133401d40374c7c500bb6ff140])) (S 6 0 gNy (S 5 0 (S 4 0 (D' 3 [L 0x1bab201412fa73a51044906d404553340843eaf94129829850087d5f14350007e388140d03ce40887d5f1416e98f8502d798900,S 11 0 (L 0x2c45005047f9d45446db3e4006eeb902146f28508a3794142aae48400800c9f40401bf4350228de50500b5e621412c3d340055724140) (S 12 (-1) (S 6 1 jjK (L 0xb11401412d86c1511b6cf9001bbae409b3ee1021e300850c800c9f4040102f95002f1284085c1a81412c3d340b67dc100)) (L 0x3a1a900605131f02581128c2050a3ff0594024654651469a81c181d35038504a84010910406024577d54320b11a8604ea1c0d401a6a07060094610140)),L 0x588a0141e797e410db67d00ddd7300526a214178c0240bc601103100193e810038aa740bc60110016bcc45045572500]) (S 13 0 gNO (D' 5 [gNN,bc2,L 0x1003002801045040,L 0x301510074028005400,L 0x10004004004400,L 0x400c0005041301045040,D' 3 [L 0x2c45005051231103451b0401b6cf9001bbae409b4261017eb7840059124143200327d0103da13040a28d81001e594c5020f1a500,L 0x588a00505c15a8544db67c400ddd71048158b400d12a1543400064fa0141b6c3540bf40850028de5050a0562d00,L 0x1784a806045d97601843a478f503aed1d04308142503405c094311101ad26814142bc5a508b3e539408d5aa850840ac5940],S 11 0 (S 3 0 gM8 (D' 6 [L 0x588a014736d9f403775cc2160580505e8601007768440c402619c304b02c01401a390050993e81015398f05005d4de140,L 0x162280509ebeb10436d9f403775cc2e55d4408729e4142d8f8c40040148fa840872aea14020384c50993e81001b1f18506873a100,L 0x6e1b8051044906d404553341368591003dd6b050d40012004450453f121423013c40b6377101366844501bab20140])) (S 3 0 (D' 3 [L 0x4078d1407df7040390c41011b3cc410db67d00ddd7314ad76101c622c40440864fa040063116140a5f64401451b500,gNh,gM6]) (D' 3 [L 0xd865b140343c885009135e141112e945136d9f1003775c415dff0c13be814505008193e80501df40a140a5f6440046e76d40,gNa,gM5])),S 11 0 (S 3 0 gM8 (SLin [(1,2),(3,5),(4,-2)] 1 (S 13 1 (L 0x81020194001001000) (D' 6 [eVm,S 13 2 bc4 (S 12 0 kjA (S 17 (-5) (D' 4 [bc2,L 0x1030400,L 0x10030098010c5040,L 0x30151007409800d400,L 0x1000407400c400,L 0x400c00050483010c5040,gNF,S 7 4 (L 0x403101c8001000800) (SLin [(4,4),(5,-1),(6,1)] 27 jke (S 13 3 jjP (L 0x7f46601861990585013b65254013ee515087e9fa01822efbaf06086524a518017105bd817142404bf10600c9f6b1182fc210400ca494a18871a340504cc82c140)))]) jjz)),L 0x6e1b8050eebba10011241b501154cd054b781450d400857604045bbb1141b9b6040043b0102b9b6040445a44141175dd0501bab20140])) (L 0x16228050a015810436d9f403775cc2e002040867b1b142ad4684004041f2810503c2f4102327d040056a34140ca904400415ff140))) (S 3 0 (D' 3 [L 0x1346045036f4610086568404507510436d9f403775cc238fc313c6011011010e672103327d040078c021408548040148ab100,gNh,gM6]) (D' 3 [L 0x29290c500e781214088738404f15f104a48dd400a6615028ff74410b520314130106dd96143977704016a40614010a90050354b9100,gNa,gM5]))]))) (S 17 0 (D' 0 [jkm,bc3]) (S 1 1 (L 0xb0b5814175f7b05024d80c1429af180506689a014417ff595018438500689858511a6a071437008681e71431444a206018525c140) (S 11 0 gND (D' 0 [SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x40214107001201005040) (S 12 (-1) (SLin [(1,2),(3,5),(4,-2)] 0 (L 0x1025000) (L 0x1d0d480604739ce018447fe0b50048ca8d4513cf85460c54408488205025fa41002100445186dcc3e180fd2f0407b1fd0140)) (L 0x84d7014214c05806045294a0181614970508cdb14540cff9941789a0f143f0017aa98141410b1c51842bbd218040dba05030a4b8140)),bc2])))))),S 13 0 (L 0x40f1000800) (D' 5 [L 0x40f2000400,L 0x403101c4011028800,L 0x102300a801045040,jkQ,jlk,jjZ,D' 0 [L 0x40f2004400,D' 3 [L 0x588a014161e1040cd2e710036d9f403775cc4518804027fe1103100193e81013684c401a5ce100120390504fe77100,L 0x1784a80600b6c351401e60154610e91e3d40ebb4741094da7140db61a850c44406b49a05076d86a1424bc5b450094da7140,L 0x306b78060215e2d140302c080611dff2f5401e5465511be8f51401a0a4b860c8c40dce2e050468292e1827038ac50094da7140]],S 17 (-2) (D' 4 [eVn,eVg,L 0x102300a8010c5040,jkP,kjz,jjY,L 0x41c2000400,S 4 2 jkz (S 13 1 gNM (D' 6 [L 0x4142000400,D' 0 [bc0,D' 3 [S 13 2 (L 0x4161008800) (L 0x382c8100162280508f1b8103a6dc300db67d00ddd73139d50100a2c430c40464fa04125d8310148fa8400536e100),L 0x700ea8060043549d180870d074610456bd3d80463107511f6c3f140448e84860d44401ff31a06236d86a140ce2cd4501f6c3f140,L 0x3c0bf034a04014110400]],L 0x7ad571409a26805105ffd6540610e1415a6a0714370029e3110032a3040886d2714038dc9850071b9314088bd84066bc60140]))]) (D' 0 [eVn,S 6 0 (L 0x12f8c21434267805019df9d00a4d12d50d5569e140a48dd400a66150362c0ad500b52031443004daedd01aab4f05004bbb814097c61050716056940) (D' 3 [S 17 (-1) (S 1 1 (L 0xb56cb143162280514f231214036d9f403775cc2cd91c40bc601103100de462414064fa04016ad96140353b6450066c8e14024b194048ab33140) (D' 4 [L 0x40f201c400,bc2,L 0x104e0047c0005040,L 0x30151002007d001400,jjy,jjM,L 0x4202004400,S 11 0 (L 0x100840b1004800) (L 0x125c10500471b614045ba8404c3ae10436d9f403775cc7f180440440464fa040d2f6c900731904008f77100398c840078c02140)])) (L 0x1482c814168836450c47f020185aefe8400b2444d40b43eb4091801d14122577c5028782e143d00c577f4142cda4c4023003a1403611c35005d4742180),L 0x1784a80600b6c351401e60154610e91e3d40ebb4741094da7140db61a850c44406b49a05076d86a1434bc5b450494da7140,L 0x306b78060215e2d140302c080611dff2f5401e5465511be8f51401a0a4b860c8c40dce2e050468292e1837038ac50494da7140])]),S 7 0 (D' 0 [eVn,D' 3 [L 0x16228050485f6314330aea8500db67d00ddd730c5880914063b444023730103100d857541402c404850148c3c14095bec400aa81900,L 0x1784a80600b6c351401e60154610e91e3d40ebb4741094da7140db61a850c44406b49a05076d86a1434bc5b450094da7140,L 0x306b78060215e2d140302c080611dff2f5401e5465511be8f51401a0a4b860c8c40dce2e050468292e1837038ac50094da7140]]) (S 17 (-2) (D' 4 [gNT,c5R,L 0x102300a801105040,jkO,kjy,jjX,L 0x41d2000400,S 4 2 jkw (S 13 1 gNL (D' 6 [L 0x4152000400,S 13 2 gNK (S 3 2 (D' 0 [bc5,D' 3 [S 12 0 (L 0x6deb111801d0d480608db84e14012ef0d060b8e16a14047fe0b50048ca8d432122085004f3e1518415105046310242441051871c2d41826e2d14500977868180) (S 17 (-5) (L 0x546b3c501099e01427dec041292375002998540d2eee1002d480c510c015ff9840a5ddc10225e3e4511c6521141fbb5e4052f1f2140) (L 0x908cd1422c450050b08031034d0c00501b6cf9001bbae40cc9f41003a9384006a1b4143201193e81069a18005005afca1418c4b14052119a140)),jkA,L 0x280050087841f004400]]) (D' 0 [bc5,D' 7 [L 0x588a0141c2323005e65a14436d9f403775cc1f082c40464fa100f18044104012d68308c9f41074ba8e850464cca140,S 13 4 bc8 (D' 3 [L 0xb51d4400588a01429586840d403e10036d9f403775cc3193e8403c601104100449f3102327d0427dc080a01f0400e410100,L 0x13da5146024cbdb14057a4505007eb08818447fe0b50048ca8d44ec4e04004b8cdd183151161220814859709c507b138100,L 0x3c0bf038a04014120400]),L 0x72d0a1409d21ae5105ffd6540610e140cbecb900cfac840172b551437004fb799025f65c4008102a146181dcc5066bc60140]])),D' 0 [bc5,L 0x341404005e65a14351068400db67d00ddd730c64fa100126044037c8010310045db3102327d04128834100162280500f70b100]]))]) (D' 0 [gNT,S 6 0 (L 0x17b47a1434267805019df9d00a4d12d50d5569e140a48dd400a66150362c0ad500b52031443004daedd01aab4f05044bbb8140bda3d050716056940) (D' 3 [S 1 1 (L 0xceab3143162280514f231214036d9f403775cc2cd91c40bc601103100de462414164fa04019d566140353b6450066c8e14024b194008ab33140) (S 11 0 (L 0x100840b1000800) (L 0x7e1d50502489aa1408cad84185ffd6540610e14084ac0c14469a81c505c0456db0400854801422ace10500877651407dc344034d40e140)),L 0x1784a80600d001d1401d31274610e91e3d40ebb474107b9bf140e1b14850c44427667a8509ad26814138d6d45047b9bf140,L 0x6eac805004fe031406e1b8051044906d40455334134f9b1003e39a850d4021eab885087e388141b86144051a89100])]))]),SLin [(4,4),(5,-1),(6,1)] 0 (D' 0 [L 0x162280501381c1001821a0510db67d00ddd730c8708100f180441040064fa04073ef9100438404014f66100,L 0x162280501381c10018c953510db67d00ddd730cb0f4d00f180441040064fa0407150c500587a64029eccc0]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x444bd024402141048040,eVg,L 0x340bd02440210105000,L 0x340bd0244024005000,bc5,jkd,bc3,S 3 0 jkU (D' 5 [gNq,gNz,gNm,gNB,bc7,jkC,bc2,S 7 1 (D' 0 [gNo,L 0x32e0b8503e1b210015feb40108420144a48dd400a6615042d480c510c07cc58c8500f30c714029d43c500d9baf140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 jky (S 13 1 bc9 (D' 6 [gNJ,D' 0 [bc0,D' 8 [L 0x105c5376014fd3e0184d11ee3500d370ed441335d8500e160c71833d10489c251461961e450059e5cf184298ae8509518e20182,S 13 2 (L 0x41b1018800) (L 0x123ea10016058050d0608036d9f403775cc4f180441040212e16451593e8105a18d04010ce010116228050e0c080),bc2]],L 0xc853040108420144a48dd400a661504747244009803a1433004870810052b044184bbb8142bb8205099e0140]))) gk8) (L 0x5db7f850043d221416e1b8051044906d4045533410a261914022dfb050d4022eecc4516a3281001501805017db28140)),D' 0 [gNp,SLin [(4,4),(5,-1),(6,1)] 6 (L 0xb114014017567400edc81d446db3e4006eeb9012d4327507d9c1d001e30085108079f95d450193e8100b2ec740061f9b940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 jjQ (S 17 (-2) (S 4 2 jkx (S 13 1 bc8 (D' 6 [gNI,S 13 2 gNH (S 3 2 (L 0x404803a00e101005040) (D' 7 [L 0x588a0141c2323005e65a14436d9f403775cc1f082c40464fa100f18044104012d68318c9f41094ba8e850064cca140,S 13 4 eVj (L 0x16228050522a910017996850d403e10036d9f403775cc3193e8403c6011041004b5a0c0f3b64414c9f410af70202807c100),L 0x72d0a1409d21ae5105ffd6540610e140cbecb900cfac840172b551437004fb799065f65c40c8102a145181dcc5026bc60140])),L 0xc853040108420144a48dd400a6615041a36045004c482143300487081001819e45244bbb8141bb8205099e0140]))) gNn)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 gNl (L 0x21c20400587a61403e82045816014436d9f403775cc4e0214400457c103100b80851081381c050593e8100)) (L 0x2eace100a77484045e65a14436d9f403775cc3193e8403c601104100845bd8145327d0400b605101123354500d813100)))]])]) bc4) (D' 0 [L 0x1099e0140c853040108420144a48dd400a6615042d480c510c0012eee050087081002b2bec509096f2140,L 0x16228014010bded50160580144db67c400ddd71043c6010511000193e805057637d141374c7c500bb6ff140]))],SLin [(4,4),(5,-1),(6,1)] 0 (D' 0 [L 0x16228050527f810436d9f403775cc1685dc4048708100f180441040064fa0401381c100438404014f66100,L 0x16228050551e4d0436d9f403775cc172d8f404b0f4d00f180441040064fa0401381c100587a64029eccc0]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x5042102300b141048040,L 0x403101c401102c800,L 0x4042102300b10105000,L 0x4042102300b4005000,bc5,jkL,bc3,S 3 0 (D' 5 [jku,c5R,jkM,jkV,bc7,jkK,gNE,S 11 0 gNb (L 0x2fb50c1d4b2040235d8101f4f8310db67d00ddd731fc6011011000dd2b10054422412a9371002daf440078c02140),S 11 0 gNb (L 0x883830288d4100bff30404507510436d9f403775cc3193e84007339102d4b20404401595e54104553d140327d04006a590140)]) (D' 5 [jld,c5R,jkY,L 0x302d00e4000400,bc7,jkD,gNE,S 7 1 (D' 0 [jlb,L 0x1a964050046bb0141268b54511b6cf9001bbae41078c02144200457fad047d3bd8500a95d31401db80c500987c3140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 jkt (S 13 1 dST (D' 6 [eVm,D' 0 [bc0,S 13 2 (L 0x41a1004800) (L 0x588a01423c6e040e9b70c036d9f403775cc4e75404028b10c3100523ea10564fa04165d8310043380400536e100)],L 0xfbb3040043d221403680b400713c314411241b501154cd044b781451140114731d516a32810015018051137f32140]))) (D' 0 [L 0x20394021004800,jk6])) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 4 2 (L 0x140b30444005002000) (D' 0 [bc0,S 13 1 (L 0x4181004800) (L 0x31cda0142af319450cf5e121401eda97501f323d0587d82450e4015bffb4149954d14012776c5024394c142135814501ebc24140)])) (D' 0 [jkW,L 0x1622805085816014436d9f403775cc47b468401d8e710310187b2f114164fa0402f3d31007b0804016518100]))),D' 0 [jlc,SLin [(4,4),(5,-1),(6,1)] 6 (L 0xb1140141359c6b511b6cf9001bbae404cc630d41f670740078c0214420045d59d049f95d450193e8100b2ec740061f9b940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 jj3 (S 17 (-2) (S 4 2 jks (S 13 1 bc4 (D' 6 [eVl,S 13 2 eVk (S 3 2 (S 12 0 (L 0xee621009af18050b379610064faf05092f5ce14017ff5950184385014118c406c2d610069a81c511c012614e0514585ac14897ae7050727d78140) (S 17 (-5) (L 0xd2984400588a014117fe64027ee0c436d9f403775cc3193e8403c60110410056f9b103ca14c404c9f410925dc2c504650a6140) jjW)) (D' 7 [L 0x220e0c0162280507be68c0179968510db67d00ddd7307b6b1101193e8403c601104101cc9f41094ba8e850064cca140,S 13 4 (L 0x41f1000800) (L 0x8838300588a0141ddd93020c27103500f8400db67d00ddd730c64fa100f18044104013da33414c9f410af70202807c100),L 0x4a915001468b40905cad0436d9f403775cc12d557407c76cc0f18044104014b80c414c9f41011441a420536fd540])),L 0x4a915001468b40905cad0436d9f403775cc12d557407c76cc0f18044104014b80c414c9f41011441a414536fd540]))) jk7)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 jkI (S 17 (-2) (D' 6 [S 13 1 jki bc4,S 13 2 bc8 (L 0x8838300588a01421748a050ccef310036d9f403775cc3193e8407c601103100450c8c5327d04084a3da1431d49c4019de6100),L 0x4a915034172b410db67d00ddd7304b555d01f1db303c60110410052e031006cd9310c9f4101d741310588a0140]) (L 0x4211004800))) (L 0x2eace100a77484045e65a14436d9f403775cc3193e8403c601104101916f60140327d0400511dd141c3f4300533eb140)))]])]) bc9) (D' 0 [L 0x1bab201403680b400713c314411241b501154cd044b78145114001f8e2050051cc7541a8ca040176dfe140,D' 2 [S 1 0 (L 0x162280141151e4c5136d9f1003775c410f1804144400064fa014010bded504dd31f1402edbfc5046a590140) (S 6 0 (L 0x403102440c1000800) (S 4 0 (L 0x6d0164019f71a941eaee041044906d40455334112de0514450007e38814017db28506a328102da02c4055b9f8940) (L 0x1bab2014611241b501154cd021bc3dc506401d1004277a050d4001f8e205005257a5414bf58c50174b321423787b8502bbfa100))),L 0x588a005046f0f7144db67c400ddd710473390400d4b20143400064fa0140f1489405622131405017cc500d4b20140,L 0x162280141151e4c5136d9f1003775c410f1804144400064fa014010bded504dd31f1402edbfc5006a590140]]))])) (by decide+kernel)
lemma iCn{j:ℕ}(d:j=0):
 a9E ⟨319600,1443200,0,138272,-1449624,1450624,413600⟩ bNS 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iCx s c b d
  norm_num[bNS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iCy s c b d
  norm_num[bNS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iCz s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bNS,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iCA s c b d
  norm_num[bNS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iCB s c b d
  norm_num[bNS,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma ibW{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,989188,56791,280376,224671⟩:tK).total
  ((⟨319600,1443200,0,138272,-1449624,1450624,413600⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado ⟨6291243,3014490,3936928,989188,56791,280376,224671⟩
   4006410 1000 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[tK.total,KP.eval] at paid
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
