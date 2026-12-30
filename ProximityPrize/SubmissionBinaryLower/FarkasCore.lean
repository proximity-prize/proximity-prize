import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FQ
inductive E where
  | v:Nat -> E
  | k:Int -> E
  | add:E -> E -> E
  | sub:E -> E -> E
  | mul:Int -> E -> E
  | mulr:E -> Int -> E
  | neg:E -> E
inductive R where
  | le:E -> E -> R
  | lt:E -> E -> R
  | ge:E -> E -> R
  | gt:E -> E -> R
  | eq:E -> E -> R
noncomputable def get (l:List Int) : Nat -> Int :=
  @List.rec Int (fun _=>Nat -> Int) (fun _=>0)
    (fun x _ ih i=>@Nat.casesOn (fun _=>Int) i x (fun j=>ih j)) l
noncomputable def den (env:List Int)(e:E) : Int :=
  @E.rec (fun _=>Int) (fun i=>get env i) (fun c=>c) (fun _ _ x y=>x + y)
    (fun _ _ x y=>x - y) (fun c _ x=>c * x) (fun _ c x=>x * c) (fun _ x=>-x) e
noncomputable def rden (env:List Int)(r:R) : Prop :=
  @R.casesOn (fun _=>Prop) r (fun a b=>den env a <= den env b) (fun a b=>den env a < den env b)
    (fun a b=>den env a >= den env b) (fun a b=>den env a > den env b)
    (fun a b=>den env a = den env b)
@[reducible] noncomputable def All (env:List Int)(rs:List R) : Prop :=
  @List.rec R (fun _=>Prop) True (fun r _ ih=>rden env r /\ ih) rs
noncomputable def nrm (e:E) : Nat :=
  @E.rec (fun _=>Nat) (fun _=>1) (fun c=>c.natAbs) (fun _ _ x y=>Nat.add x y)
    (fun _ _ x y=>Nat.add x y) (fun c _ x=>Nat.mul c.natAbs x) (fun _ c x=>Nat.mul c.natAbs x)
    (fun _ x=>x) e
noncomputable def ev (env:List Int)(e:E) : Int :=
  @E.rec (fun _=>Int) (fun i=>get env i) (fun c=>c) (fun _ _ x y=>Int.add x y)
    (fun _ _ x y=>Int.sub x y) (fun c _ x=>Int.mul c x) (fun _ c x=>Int.mul x c)
    (fun _ x=>Int.neg x) e
noncomputable def val (env:List Int)(r:R) : Int :=
  @R.casesOn (fun _=>Int) r (fun a b=>Int.sub (ev env b) (ev env a))
    (fun a b=>Int.sub (Int.sub (ev env b) (ev env a)) 1)
    (fun a b=>Int.sub (ev env a) (ev env b))
    (fun a b=>Int.sub (Int.sub (ev env a) (ev env b)) 1)
    (fun a b=>Int.sub (ev env b) (ev env a))
noncomputable def rn (r:R) : Nat :=
  @R.casesOn (fun _=>Nat) r (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
    (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
    (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
noncomputable def isEq (r:R) : Bool :=
  @R.casesOn (fun _=>Bool) r (fun _ _=>false) (fun _ _=>false) (fun _ _=>false)
    (fun _ _=>false) (fun _ _=>true)
noncomputable def run (env:List Int)(a:List R) : List Int -> Int × Nat × Bool :=
  @List.rec R (fun _=>List Int -> Int × Nat × Bool) (fun _=>(0,0,true))
    (fun r _ ih ws=>@List.casesOn Int (fun _=>Int × Nat × Bool) ws (0,0,true)
      (fun w ws'=>@Prod.casesOn Int (Nat × Bool) (fun _=>Int × Nat × Bool) (ih ws')
        (fun v mo=>@Prod.casesOn Nat Bool (fun _=>Int × Nat × Bool) mo
          (fun m ok=>(Int.add v (Int.mul w (val env r)),Nat.add m (Nat.mul w.natAbs (rn r)),
            (isEq r || decide (0 <= w)) && ok))))) a
noncomputable def isGeo (B:Int) : Int -> List Int -> Bool :=
  fun p l=>@List.rec Int (fun _=>Int -> Bool) (fun _=>true)
    (fun x _ ih p=>decide (x = p) && ih (Int.mul p B)) l p
noncomputable def fin (B:Int)(t:Int × Nat × Bool) : Bool :=
  @Prod.casesOn Int (Nat × Bool) (fun _=>Bool) t (fun v mo =>
    @Prod.casesOn Nat Bool (fun _=>Bool) mo (fun m ok =>
      ok && decide (v < 0) && decide (Int.neg v <= (m:Int)) && decide (2 * (m:Int) < B)))
noncomputable def checkB (a:List Int)(B:Int)(b:List R)(c:List Int) : Bool :=
  isGeo B B a && fin B (run a b c)
section Sound
lemma get_nil (i:Nat) : get [] i = 0:=rfl
lemma uCId (x:Int)(l:List Int) : get (x :: l) 0 = x:=rfl
lemma uCIc (x:Int)(l:List Int)(i:Nat) : get (x :: l) (i + 1) = get l i:=rfl
variable (env:List Int)
lemma den_v (i:Nat) : den env (.v i) = get env i:=rfl
lemma den_k (c:Int) : den env (.k c) = c:=rfl
lemma den_add (a b:E) : den env (.add a b) = den env a + den env b:=rfl
lemma den_sub (a b:E) : den env (.sub a b) = den env a - den env b:=rfl
lemma den_mul (c:Int)(a:E) : den env (.mul c a) = c * den env a:=rfl
lemma den_mulr (a:E)(c:Int) : den env (.mulr a c) = den env a * c:=rfl
lemma den_neg (a:E) : den env (.neg a) = -den env a:=rfl
lemma isub (a b:Int) : Int.sub a b = a - b:=rfl
lemma ev_eq_den : ∀ e:E,ev env e = den env e
  | .v i=>rfl
  | .k c=>rfl
  | .add a b=>by
    show Int.add (ev env a) (ev env b) = den env a + den env b
    rw[ev_eq_den a,ev_eq_den b];rfl
  | .sub a b=>by
    show Int.sub (ev env a) (ev env b) = den env a - den env b
    rw[ev_eq_den a,ev_eq_den b];rfl
  | .mul c a=>by
    show Int.mul c (ev env a) = c * den env a
    rw[ev_eq_den a];rfl
  | .mulr a c=>by
    show Int.mul (ev env a) c = den env a * c
    rw[ev_eq_den a];rfl
  | .neg a=>by
    show Int.neg (ev env a) = -den env a
    rw[ev_eq_den a];rfl
lemma nrm_v (i:Nat) : nrm (.v i) = 1:=rfl
lemma nrm_k (c:Int) : nrm (.k c) = c.natAbs:=rfl
lemma nrm_add (a b:E) : nrm (.add a b) = nrm a + nrm b:=rfl
lemma nrm_sub (a b:E) : nrm (.sub a b) = nrm a + nrm b:=rfl
lemma nrm_mul (c:Int)(a:E) : nrm (.mul c a) = c.natAbs * nrm a:=rfl
lemma nrm_mulr (a:E)(c:Int) : nrm (.mulr a c) = c.natAbs * nrm a:=rfl
lemma nrm_neg (a:E) : nrm (.neg a) = nrm a:=rfl
def dot:List Int -> List Int -> Int
  | x :: xs,e :: es=>x * e + dot xs es
  | _,_=>0
def addL:List Int -> List Int -> List Int
  | [],ys=>ys
  | x :: xs,[]=>x :: xs
  | x :: xs,y :: ys=>(x + y) :: addL xs ys
def scaleL (c:Int) : List Int -> List Int
  | []=>[]
  | x :: xs=>c * x :: scaleL c xs
def unitL:Nat -> List Int
  | 0=>[1]
  | n + 1=>0 :: unitL n
lemma dot_addL : ∀ (xs ys env:List Int),dot (addL xs ys) env = dot xs env + dot ys env
  | [],ys,env=>by simp[addL,dot]
  | x :: xs,[],env=>by cases env <;> simp[addL,dot]
  | x :: xs,y :: ys,[]=>by simp[addL,dot]
  | x :: xs,y :: ys,e :: es=>by
    simp only[addL,dot,dot_addL xs ys es];ring
lemma dot_scaleL (c:Int) : ∀ (xs env:List Int),dot (scaleL c xs) env = c * dot xs env
  | [],env=>by simp[scaleL,dot]
  | x :: xs,[]=>by simp[scaleL,dot]
  | x :: xs,e :: es=>by simp only[scaleL,dot,dot_scaleL c xs es];ring
lemma uAwO : ∀ (i:Nat)(env:List Int),dot (unitL i) env = get env i
  | 0,[]=>rfl
  | 0,e :: es=>by simp[unitL,dot,uCId]
  | n + 1,[]=>by simp[unitL,dot,get_nil]
  | n + 1,e :: es=>by simp[unitL,dot,uCIc,uAwO n es]
def lin:E -> List Int
  | .v i=>unitL (i + 1)
  | .k c=>[c]
  | .add a b=>addL (lin a) (lin b)
  | .sub a b=>addL (lin a) (scaleL (-1) (lin b))
  | .mul c a=>scaleL c (lin a)
  | .mulr a c=>scaleL c (lin a)
  | .neg a=>scaleL (-1) (lin a)
lemma den_eq_lin : ∀ a:E,den env a = dot (lin a) (1 :: env)
  | .v i=>by
    rw[den_v,lin,uAwO];rfl
  | .k c=>by simp[den_k,lin,dot]
  | .add a b=>by rw[den_add,lin,dot_addL,den_eq_lin a,den_eq_lin b]
  | .sub a b=>by
    rw[den_sub,lin,dot_addL,dot_scaleL,den_eq_lin a,den_eq_lin b];ring
  | .mul c a=>by rw[den_mul,lin,dot_scaleL,den_eq_lin a]
  | .mulr a c=>by rw[den_mulr,lin,dot_scaleL,den_eq_lin a];ring
  | .neg a=>by rw[den_neg,lin,dot_scaleL,den_eq_lin a];ring
def bnd (M:Nat)(xs:List Int) : Prop:=∀ x ∈ xs,x.natAbs <= M
lemma bnd_nil (M:Nat) : bnd M []:=by simp[bnd]
lemma bnd_cons {M:Nat} {x:Int} {xs:List Int} : bnd M (x :: xs) ↔ x.natAbs <= M /\ bnd M xs:=by simp[bnd]
lemma bnd_mono {M N:Nat} {xs:List Int}(h:M <= N)(a:bnd M xs) : bnd N xs :=
  fun x hx'=>le_trans (a x hx') h
lemma bnd_addL {M N:Nat} : ∀ {xs ys:List Int},bnd M xs -> bnd N ys -> bnd (M + N) (addL xs ys)
  | [],ys,_,hy=>bnd_mono (by omega) hy
  | x :: xs,[],hx,_=>bnd_mono (by omega) hx
  | x :: xs,y :: ys,hx,hy=>by
    rw[bnd_cons] at hx hy;rw[addL,bnd_cons];exact ⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1),bnd_addL hx.2 hy.2⟩
lemma bnd_scaleL {M:Nat}(c:Int) : ∀ {xs:List Int},bnd M xs -> bnd (c.natAbs * M) (scaleL c xs)
  | [],_=>bnd_nil _
  | x :: xs,hx=>by
    rw[bnd_cons] at hx;rw[scaleL,bnd_cons,Int.natAbs_mul];exact ⟨Nat.mul_le_mul_left _ hx.1,bnd_scaleL c hx.2⟩
lemma bnd_unitL : ∀ i:Nat,bnd 1 (unitL i)
  | 0=>by simp[bnd,unitL]
  | n + 1=>by rw[unitL,bnd_cons];exact ⟨by simp,bnd_unitL n⟩
lemma bnd_lin : ∀ a:E,bnd (nrm a) (lin a)
  | .v i=>by rw[nrm_v,lin];exact bnd_unitL _
  | .k c=>by rw[nrm_k,lin,bnd_cons];exact ⟨le_refl _,bnd_nil _⟩
  | .add a b=>by rw[nrm_add,lin];exact bnd_addL (bnd_lin a) (bnd_lin b)
  | .sub a b=>by
    rw[nrm_sub,lin];have:=bnd_addL (bnd_lin a) (bnd_scaleL (-1) (bnd_lin b));simpa using this
  | .mul c a=>by rw[nrm_mul,lin];exact bnd_scaleL c (bnd_lin a)
  | .mulr a c=>by rw[nrm_mulr,lin];exact bnd_scaleL c (bnd_lin a)
  | .neg a=>by
    rw[nrm_neg,lin];have:=bnd_scaleL (-1) (bnd_lin a);simpa using this
def nfL:R -> List Int
  | .le a b=>addL (lin b) (scaleL (-1) (lin a))
  | .lt a b=>addL (addL (lin b) (scaleL (-1) (lin a))) [-1]
  | .ge a b=>addL (lin a) (scaleL (-1) (lin b))
  | .gt a b=>addL (addL (lin a) (scaleL (-1) (lin b))) [-1]
  | .eq a b=>addL (lin b) (scaleL (-1) (lin a))
lemma dot_m1:dot [-1] (1 :: env) = -1:=by simp[dot]
lemma val_eq (r:R) : val env r = dot (nfL r) (1 :: env):=by
  cases r with
  | le a b =>
    show Int.sub (ev env b) (ev env a) = _
    rw[isub,nfL,dot_addL,dot_scaleL,ev_eq_den,ev_eq_den,den_eq_lin,den_eq_lin];ring
  | lt a b =>
    show Int.sub (Int.sub (ev env b) (ev env a)) 1 = _
    rw[isub,isub,nfL,dot_addL,dot_addL,dot_scaleL,dot_m1,ev_eq_den,ev_eq_den,den_eq_lin,
      den_eq_lin];ring
  | ge a b =>
    show Int.sub (ev env a) (ev env b) = _
    rw[isub,nfL,dot_addL,dot_scaleL,ev_eq_den,ev_eq_den,den_eq_lin,den_eq_lin];ring
  | gt a b =>
    show Int.sub (Int.sub (ev env a) (ev env b)) 1 = _
    rw[isub,isub,nfL,dot_addL,dot_addL,dot_scaleL,dot_m1,ev_eq_den,ev_eq_den,den_eq_lin,
      den_eq_lin];ring
  | eq a b =>
    show Int.sub (ev env b) (ev env a) = _
    rw[isub,nfL,dot_addL,dot_scaleL,ev_eq_den,ev_eq_den,den_eq_lin,den_eq_lin];ring
lemma bnd_nfL (r:R) : bnd (rn r) (nfL r):=by
  have h1:bnd 1 [-1]:=by simp[bnd]
  cases r with
  | le a b =>
    have:=bnd_addL (bnd_lin b) (bnd_scaleL (-1) (bnd_lin a));exact bnd_mono (by show _ <= Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | lt a b =>
    have:=bnd_addL (bnd_addL (bnd_lin b) (bnd_scaleL (-1) (bnd_lin a))) h1;exact bnd_mono (by show _ <= Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | ge a b =>
    have:=bnd_addL (bnd_lin a) (bnd_scaleL (-1) (bnd_lin b));exact bnd_mono (by show _ <= Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | gt a b =>
    have:=bnd_addL (bnd_addL (bnd_lin a) (bnd_scaleL (-1) (bnd_lin b))) h1;exact bnd_mono (by show _ <= Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | eq a b =>
    have:=bnd_addL (bnd_lin b) (bnd_scaleL (-1) (bnd_lin a));exact bnd_mono (by show _ <= Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
lemma val_nonneg (r:R)(h:rden env r) : 0 <= val env r /\ (isEq r = true -> val env r = 0):=by
  cases r with
  | le a b =>
    have c:den env a <= den env b:=h;refine ⟨?_,fun he=>absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 <= Int.sub (ev env b) (ev env a)
    rw[isub,ev_eq_den,ev_eq_den];omega
  | lt a b =>
    have c:den env a < den env b:=h;refine ⟨?_,fun he=>absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 <= Int.sub (Int.sub (ev env b) (ev env a)) 1
    rw[isub,isub,ev_eq_den,ev_eq_den];omega
  | ge a b =>
    have c:den env a >= den env b:=h;refine ⟨?_,fun he=>absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 <= Int.sub (ev env a) (ev env b)
    rw[isub,ev_eq_den,ev_eq_den];omega
  | gt a b =>
    have c:den env a > den env b:=h;refine ⟨?_,fun he=>absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 <= Int.sub (Int.sub (ev env a) (ev env b)) 1
    rw[isub,isub,ev_eq_den,ev_eq_den];omega
  | eq a b =>
    have c:den env a = den env b:=h
    have d:val env (.eq a b) = 0:=by
      show Int.sub (ev env b) (ev env a) = 0
      rw[isub,ev_eq_den,ev_eq_den];omega
    exact ⟨by rw[d],fun _=>d⟩
def combL:List R -> List Int -> List Int
  | r :: rs,w :: ws=>addL (combL rs ws) (scaleL w (nfL r))
  | _,_=>[]
lemma run_nil (a:List Int) : run env [] a = (0,0,true):=rfl
lemma uDJ0 (r:R)(a:List R) : run env (r :: a) [] = (0,0,true):=rfl
lemma uAHt (r:R) (rs:List R) (w:Int) (ws:List Int) :
    run env (r :: rs) (w :: ws) =
      (Int.add (run env rs ws).1 (Int.mul w (val env r)),
        Nat.add (run env rs ws).2.1 (Nat.mul w.natAbs (rn r)),
        (isEq r || decide (0 <= w)) && (run env rs ws).2.2):=rfl
lemma run_fst : ∀ (rs:List R) (ws:List Int),(run env rs ws).1 = dot (combL rs ws) (1 :: env)
  | [],ws=>by rw[run_nil];cases ws <;> simp[combL,dot]
  | r :: rs, []=>by rw[uDJ0];simp[combL,dot]
  | r :: rs,w :: ws=>by
    rw[uAHt,combL,dot_addL,dot_scaleL, <- run_fst rs ws, <- val_eq];rfl
lemma run_bnd : ∀ (rs:List R) (ws:List Int),bnd (run env rs ws).2.1 (combL rs ws)
  | [],ws=>by cases ws <;> simp[combL,bnd]
  | r :: rs, []=>by simp[combL,bnd]
  | r :: rs,w :: ws=>by
    rw[uAHt,combL]
    exact bnd_addL (run_bnd rs ws) (bnd_scaleL w (bnd_nfL r))
lemma All_cons (r:R)(a:List R) : All env (r :: a) = (rden env r /\ All env a):=rfl
lemma run_nonneg (envB:List Int) : ∀ (rs:List R) (ws:List Int),All env rs ->
    (run envB rs ws).2.2 = true -> 0 <= dot (combL rs ws) (1 :: env)
  | [],ws,_,_=>by cases ws <;> simp[combL,dot]
  | r :: rs, [],_,_=>by simp[combL,dot]
  | r :: rs,w :: ws,h,hok=>by
    rw[All_cons] at h
    rw[uAHt] at hok
    simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hok
    have ih:=run_nonneg envB rs ws h.2 hok.2
    have hv:=val_nonneg env r h.1
    rw[combL,dot_addL,dot_scaleL, <- val_eq]
    rcases hok.1 with he | hw
    . rw[hv.2 he];omega
    . have:=Int.mul_nonneg hw hv.1;omega
def geoL (B:Int) : Nat -> Int -> List Int
  | 0,_=>[]
  | n + 1,p=>p :: geoL B n (p * B)
lemma isGeo_cons (B p x:Int)(l:List Int) :
    isGeo B p (x :: l) = (decide (x = p) && isGeo B (Int.mul p B) l):=rfl
lemma isGeo_eq (B:Int) : ∀ (l:List Int)(p:Int),isGeo B p l = true -> l = geoL B l.length p
  | [],p,_=>rfl
  | x :: l,p,h=>by
    rw[isGeo_cons] at h;simp only[Bool.and_eq_true,decide_eq_true_eq] at h;have a:=isGeo_eq B l _ h.2;rw[List.length_cons,geoL,h.1];exact congrArg (List.cons p) a
lemma uAdr (B:Int) : ∀ (n:Nat)(g:List Int)(p q:Int),
    dot g (geoL B n (p * q)) = p * dot g (geoL B n q)
  | 0,g,p,q=>by cases g <;> simp[geoL,dot]
  | n + 1,[],p,q=>by simp[geoL,dot]
  | n + 1,x :: g,p,q=>by
    rw[geoL,geoL,dot,dot,mul_assoc,uAdr B n g p (q * B)];ring
lemma uBQb (B h a:Int)(M:Nat)(b : 2 * (M:Int) < B)(c:a.natAbs <= M)(d : (a + B * h).natAbs <= M) : h = 0:=by
  rcases lt_trichotomy h 0 with hl | he | hg
  . have:B * h <= -B:=by nlinarith
    omega
  . exact he
  . have:B <= B * h:=by nlinarith
    omega
lemma uAtz (B:Int)(M:Nat)(b : 2 * (M:Int) < B) :
    ∀ (n:Nat)(g:List Int),bnd M g -> dot g (geoL B n 1) = 0 ->
      ∀ e:List Int,e.length = n -> dot g e = 0
  | 0,g,_,_,e,he=>by
    rw[List.length_eq_zero_iff] at he;subst he;cases g <;> rfl
  | n + 1,[],_,_,e,_=>by cases e <;> rfl
  | n + 1,a :: g,hb,h0,e,he=>by
    rw[bnd_cons] at hb;rw[geoL,dot,mul_one,show (1:Int) * B = B * 1 by ring,uAdr] at h0
    have c:=uBQb B (dot g (geoL B n 1)) a M b hb.1 (by rw[h0];simp)
    rw[c] at h0;have ha:a = 0:=by simpa using h0
    cases e with
    | nil=>simp at he
    | cons x e =>
      simp only[List.length_cons,Nat.add_right_cancel_iff] at he;rw[dot,ha,uAtz B M b n g hb.2 c e he];simp
lemma fin_eq (B V:Int)(m:Nat)(a:Bool) :
    fin B (V,m,a) = (a && decide (V < 0) && decide (Int.neg V <= (m:Int)) && decide (2 * (m:Int) < B)) :=
  rfl
lemma checkB_eq (a:List Int)(B:Int)(b:List R)(c:List Int) :
    checkB a B b c = (isGeo B B a && fin B (run a b c)):=rfl
end Sound
lemma refuteB (env envB:List Int) (B:Int) (rs:List R) (ws:List Int) (h:All env rs)
    (hlen:env.length = envB.length) (hc:checkB envB B rs ws = true) : False:=by
  rw[checkB_eq] at hc
  simp only[Bool.and_eq_true] at hc
  obtain ⟨hgeo,hfin⟩:=hc
  have hV:=run_fst envB rs ws
  have hM:=run_bnd envB rs ws
  have hok:=run_nonneg env envB rs ws h
  generalize hr:run envB rs ws = t at hfin hV hM hok
  obtain ⟨V,m,ok⟩:=t
  rw[fin_eq] at hfin
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hfin
  obtain ⟨⟨⟨hok',hneg⟩,hVm⟩,hB⟩:=hfin
  have h0:=hok hok'
  simp only at hV hM
  have hVm' : -V <= (m:Int):=hVm
  have hgeo':=isGeo_eq B envB B hgeo
  generalize hf:combL rs ws = f at hV hM h0
  cases f with
  | nil=>simp only[dot] at hV;omega
  | cons c g =>
    rw[bnd_cons] at hM
    have hV' : V = c + dot g envB:=by rw[hV,dot,mul_one]
    have hmul:=uAdr B envB.length g B 1
    rw[mul_one] at hmul
    have hgB:dot g envB = B * dot g (geoL B envB.length 1):=by
      rw[<- hmul];exact congrArg (dot g) hgeo'
    rw[hgB] at hV'
    have hz:=uBQb B (dot g (geoL B envB.length 1)) c m hB hM.1 (by rw[<- hV'];omega)
    have hzero:=uAtz B m hB envB.length g hM.2 hz env hlen
    rw[dot,mul_one,hzero,add_zero] at h0
    rw[hz,mul_zero,add_zero] at hV'
    omega
lemma uDAb (env a:List Int)(B:Int)(b:List R)(c:List Int)(h:All env b)(d:env.length = a.length)(e:checkB a B b c = true) : False :=
  refuteB env a B b c h d e
noncomputable def geoList (B:Int)(n:Nat)(p:Int) : List Int :=
  @Nat.rec (fun _=>Int -> List Int) (fun _=>[]) (fun _ ih p=>p :: ih (Int.mul p B)) n p
lemma uAwM (B:Int) : ∀ (n:Nat)(p:Int),(geoList B n p).length = n
  | 0,_=>rfl
  | n + 1,p=>by
    show (p :: geoList B n (Int.mul p B)).length = n + 1
    rw[List.length_cons,uAwM B n]
lemma uAkm (env:List Int)(N:Nat)(B:Int)(a:List R)(b:List Int)(h:All env a)(c:env.length = N)(d:checkB (geoList B N B) B a b = true) : False :=
  uDAb env (geoList B N B) B a b h (by rw[uAwM];exact c) d
structure C where
  rs:List R
  ws:List Int
def bb (n:Nat) : Int :=
  if n <= 10 then 2147483648 else if 22 <= n then 33554432 else 72057594037927936
section FastOKC
private abbrev ZVec:=Nat -> Int
private abbrev ZForm:=ZVec -> Int
private def ztail (x:ZVec) : ZVec:=fun i=>x (i + 1)
private noncomputable def zinputs (env:List Int) : ZVec
  | 0=>1
  | i + 1=>get env i
private inductive FitsZ (B:Int) : Int -> Int -> ZForm -> Prop
  | done {r:Int}(h : 0 <= r) : FitsZ B 0 r (fun _=>0)
  | put {p r:Int} {f:ZForm}(a:Int)(ha : |a| <= r)(h:FitsZ B p r f) :
      FitsZ B (a + B * p) r (fun x=>a * x 0 + f (ztail x))
private lemma FitsZ.weaken {B p r s f}(u:FitsZ B p r f)(h:r <= s) : FitsZ B p s f:=by
  induction u with
  | done hn=>exact .done (hn.trans h)
  | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
private lemma FitsZ.total {B p q r t f g}(u:FitsZ B p r f)(v:FitsZ B q t g) :
    FitsZ B (p + q) (r + t) (fun x=>f x + g x):=by
  induction u generalizing q g t with
  | done h =>
    simp only[zero_add];exact v.weaken (le_add_of_nonneg_left h)
  | @put p r f a ha u ih =>
    cases v with
    | done ht =>
      simp only[add_zero];exact (FitsZ.put a ha u).weaken (le_add_of_nonneg_right ht)
    | @put q t g b hb v =>
      have h:=FitsZ.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v);rw[show a + B * p + (b + B * q) = a + b + B * (p + q) by ring]
      convert h using 1
      funext x;ring
private lemma FitsZ.scale {B p r f}(k:Int)(u:FitsZ B p r f) :
    FitsZ B (k * p) (|k| * r) (fun x=>k * f x):=by
  induction u with
  | done h =>
    simp only[mul_zero];exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih =>
    have h:=FitsZ.put (k * a) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw[show k * (a + B * p) = k * a + B * (k * p) by ring]
    convert h using 1
    funext x;ring
private lemma FitsZ.zero {B p r f}(u:FitsZ B p r f)(c : 0 < B)(bound:r < B)(b:p = 0)(x:ZVec) : f x = 0:=by
  induction u generalizing x with
  | done=>rfl
  | @put p r f a ha _ ih =>
    have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
    have z:a = 0 /\ p = 0:=by
      have h1:B * p = -a:=by linarith
      have h2:p = 0:=by
        by_contra hp
        rcases lt_or_gt_of_ne hp with hlt | hgt
        . nlinarith
        . nlinarith
      subst h2;exact ⟨by linarith,rfl⟩
    simp only[z.1,zero_mul,zero_add];exact ih bound z.2 _
private lemma FitsZ.atom (B c:Int) : FitsZ B c |c| (fun x=>c * x 0):=by simpa using FitsZ.put (B:=B) c le_rfl (.done (abs_nonneg _))
private lemma FitsZ.coeff (B:Int) : ∀ i:Nat,FitsZ B (B ^ i) 1 (fun x=>x i)
  | 0=>by
    have a:=FitsZ.put (B:=B) 1 (show |(1:Int)| <= 1 by decide) (.done (by decide))
    simpa using a
  | i + 1=>by
    have a:=FitsZ.put (B:=B) 0 (show |(0:Int)| <= 1 by decide) (FitsZ.coeff B i)
    simpa [ztail,pow_succ'] using a
private structure ZN3 where
  p:Nat
  n:Nat
  r:Nat
private noncomputable def evNZ (sh:Nat)(e:E) : ZN3 :=
  @E.rec (fun _=>ZN3)
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)),0,1⟩)
    (fun c=>@Int.casesOn (fun _=>ZN3) c
      (fun m=>⟨m,0,m⟩)
      (fun m=>let d:=Nat.succ m;⟨0,d,d⟩))
    (fun _ _ a b=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) b fun bp bn br =>
        ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩)
    (fun _ _ a b=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) b fun bp bn br =>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
    (fun c _ a=>@Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let d:=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul d an,Nat.mul d ap,Nat.mul d ar⟩))
    (fun _ c a=>@Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let d:=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨Nat.mul d an,Nat.mul d ap,Nat.mul d ar⟩))
    (fun _ a=>@ZN3.casesOn (fun _=>ZN3) a fun ap an ar=>⟨an,ap,ar⟩)
    e
private noncomputable def valNZ (sh:Nat)(r:R) : ZN3 :=
  @R.casesOn (fun _=>ZN3) r
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) (evNZ sh b) fun bp bn br =>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) (evNZ sh b) fun bp bn br =>
        ⟨Nat.succ (Nat.add ap bn),Nat.add an bp,Nat.succ (Nat.add ar br)⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) (evNZ sh b) fun bp bn br =>
        ⟨Nat.add bp an,Nat.add bn ap,Nat.add ar br⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) (evNZ sh b) fun bp bn br =>
        ⟨Nat.succ (Nat.add bp an),Nat.add bn ap,Nat.succ (Nat.add ar br)⟩)
    (fun a b=>@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) (evNZ sh b) fun bp bn br =>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
private def CanZ (env:List Int)(B v a:Int) : Prop :=
  ∃ f:ZForm,FitsZ B v a f /\ f (zinputs env) <= 0
private lemma evNZ_v (sh i:Nat) : evNZ sh (.v i) = ⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)),0,1⟩:=rfl
private lemma evNZ_k (sh:Nat)(c:Int) : evNZ sh (.k c) = @Int.casesOn (fun _=>ZN3) c (fun m=>⟨m,0,m⟩) (fun m=>let a:=Nat.succ m;⟨0,a,a⟩):=rfl
private lemma evNZ_add (sh:Nat)(a b:E) : evNZ sh (.add a b) =
    @ZN3.casesOn (fun _=>ZN3) (evNZ sh a) (fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) (evNZ sh b) fun bp bn br=>⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩):=rfl
private lemma evNZ_sub (sh:Nat)(a b:E) : evNZ sh (.sub a b) =
    @ZN3.casesOn (fun _=>ZN3) (evNZ sh a) (fun ap an ar =>
      @ZN3.casesOn (fun _=>ZN3) (evNZ sh b) fun bp bn br=>⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩):=rfl
private lemma evNZ_mul (sh:Nat)(c:Int)(a:E) : evNZ sh (.mul c a) =
    @Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let b:=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar=>⟨Nat.mul b an,Nat.mul b ap,Nat.mul b ar⟩):=rfl
private lemma evNZ_mulr (sh:Nat)(a:E)(c:Int) : evNZ sh (.mulr a c) =
    @Int.casesOn (fun _=>ZN3) c
      (fun m=>@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let b:=Nat.succ m;@ZN3.casesOn (fun _=>ZN3) (evNZ sh a) fun ap an ar=>⟨Nat.mul b an,Nat.mul b ap,Nat.mul b ar⟩):=rfl
private lemma evNZ_neg (sh:Nat)(a:E) : evNZ sh (.neg a) =
    @ZN3.casesOn (fun _=>ZN3) (evNZ sh a) (fun ap an ar=>⟨an,ap,ar⟩):=rfl
private lemma evNZ_fits (env:List Int) (sh:Nat) : ∀ e:E,
    ∃ f:ZForm,FitsZ ((2:Int) ^ sh) ((evNZ sh e).p - (evNZ sh e).n) (evNZ sh e).r f /\
      f (zinputs env) = den env e
  | .v i=>by
    rw[evNZ_v]
    refine ⟨fun x=>x (i + 1), ?_,rfl⟩
    change FitsZ ((2:Int) ^ sh) (((1 <<< (sh * (i + 1)) : Nat) : Int) - (0:Nat)) (1:Nat) _
    rw[Nat.shiftLeft_eq,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one,Nat.cast_pow,pow_mul]
    exact FitsZ.coeff ((2:Int) ^ sh) (i + 1)
  | .k c=>by
    rw[evNZ_k]
    cases c with
    | ofNat m =>
      refine ⟨fun x=>(m:Int) * x 0, ?_,by simp[den,zinputs]⟩
      change FitsZ ((2:Int) ^ sh) ((m:Int) - (0:Nat)) (m:Nat) _
      simpa using FitsZ.atom ((2:Int) ^ sh) (m:Int)
    | negSucc m =>
      refine ⟨fun x=>(Int.negSucc m) * x 0, ?_,by simp[den,zinputs]⟩
      change FitsZ ((2:Int) ^ sh) ((0:Nat) - ((Nat.succ m:Nat) : Int)) ((Nat.succ m:Nat) : Int) _
      have h:=FitsZ.atom ((2:Int) ^ sh) (Int.negSucc m)
      rw[abs_of_neg (Int.negSucc_lt_zero m)] at h
      convert h using 1
      . rw[Int.negSucc_eq];push_cast;ring
      . rw[Int.negSucc_eq];push_cast;ring
  | .add a b=>by
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a
    obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    rw[evNZ_add]
    cases h1:evNZ sh a with | mk ap an ar =>
    cases h2:evNZ sh b with | mk bp bn br =>
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x + fb x, ?_,by simp[den,eva,evb]⟩
    convert hfa.total hfb using 1 <;> simp only[Nat.add_eq,Nat.cast_add] <;> ring
  | .sub a b=>by
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a
    obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    rw[evNZ_sub]
    cases h1:evNZ sh a with | mk ap an ar =>
    cases h2:evNZ sh b with | mk bp bn br =>
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x + (-1) * fb x, ?_,by simp[den,eva,evb];ring⟩
    convert hfa.total (hfb.scale (-1)) using 1 <;> simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul] <;> ring
  | .mul c a=>by
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a
    rw[evNZ_mul]
    cases h1:evNZ sh a with | mk ap an ar =>
    rw[h1] at hfa;dsimp only at hfa
    cases c with
    | ofNat m =>
      dsimp only
      refine ⟨fun x=>(m:Int) * fa x, ?_,by simp[den,eva]⟩
      convert hfa.scale (m:Int) using 1
      . simp only[Nat.mul_eq,Nat.cast_mul];ring
      . simp only[Nat.mul_eq,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg m)]
    | negSucc m =>
      dsimp only
      refine ⟨fun x=>Int.negSucc m * fa x, ?_,by simp[den,eva]⟩
      convert hfa.scale (Int.negSucc m) using 1
      . simp only[Nat.mul_eq,Nat.cast_mul,Int.negSucc_eq];push_cast;ring
      . rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];simp only[Nat.mul_eq,Nat.cast_mul];push_cast;ring
  | .mulr a c=>by
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a
    rw[evNZ_mulr]
    cases h1:evNZ sh a with | mk ap an ar =>
    rw[h1] at hfa;dsimp only at hfa
    cases c with
    | ofNat m =>
      dsimp only
      refine ⟨fun x=>(m:Int) * fa x, ?_,by simp[den,eva,mul_comm]⟩
      convert hfa.scale (m:Int) using 1
      . simp only[Nat.mul_eq,Nat.cast_mul];ring
      . simp only[Nat.mul_eq,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg m)]
    | negSucc m =>
      dsimp only
      refine ⟨fun x=>Int.negSucc m * fa x, ?_,by simp[den,eva,mul_comm]⟩
      convert hfa.scale (Int.negSucc m) using 1
      . simp only[Nat.mul_eq,Nat.cast_mul,Int.negSucc_eq];push_cast;ring
      . rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];simp only[Nat.mul_eq,Nat.cast_mul];push_cast;ring
  | .neg a=>by
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a
    rw[evNZ_neg]
    cases h1:evNZ sh a with | mk ap an ar =>
    rw[h1] at hfa;dsimp only at hfa ⊢
    refine ⟨fun x=>(-1) * fa x, ?_,by simp[den,eva]⟩
    convert hfa.scale (-1) using 1 <;> simp[abs_neg,abs_one] <;> ring
private lemma valNZ_pos {env:List Int} {sh:Nat} {r:R}(c:rden env r) :
    CanZ env ((2:Int) ^ sh) ((valNZ sh r).p - (valNZ sh r).n) (valNZ sh r).r:=by
  cases r with
  | le a b =>
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a;obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    dsimp only[valNZ];cases h1:evNZ sh a;cases h2:evNZ sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x + (-1) * fb x,?_,?_⟩
    . convert hfa.total (hfb.scale (-1)) using 1 <;> simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul] <;> ring
    . change den env a <= den env b at c;linarith
  | lt a b =>
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a;obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    dsimp only[valNZ];cases h1:evNZ sh a;cases h2:evNZ sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>(fa x + (-1) * fb x) + 1 * x 0,?_,?_⟩
    . convert (hfa.total (hfb.scale (-1))).total (FitsZ.atom ((2:Int) ^ sh) 1) using 1
      . simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one];ring
      . have d : |(1:Int)| = 1:=by decide
        simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one,abs_neg,abs_one,one_mul,d];try ring
    . simp only[zinputs,eva,evb];change den env a < den env b at c;omega
  | ge a b =>
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a;obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    dsimp only[valNZ];cases h1:evNZ sh a;cases h2:evNZ sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fb x + (-1) * fa x,?_,?_⟩
    . convert hfb.total (hfa.scale (-1)) using 1 <;> simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul] <;> ring
    . change den env a >= den env b at c;linarith
  | gt a b =>
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a;obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    dsimp only[valNZ];cases h1:evNZ sh a;cases h2:evNZ sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>(fb x + (-1) * fa x) + 1 * x 0,?_,?_⟩
    . convert (hfb.total (hfa.scale (-1))).total (FitsZ.atom ((2:Int) ^ sh) 1) using 1
      . simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one];ring
      . have d : |(1:Int)| = 1:=by decide
        simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one,abs_neg,abs_one,one_mul,d];try ring
    . simp only[zinputs,eva,evb];change den env a > den env b at c;omega
  | eq a b =>
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a;obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    dsimp only[valNZ];cases h1:evNZ sh a;cases h2:evNZ sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fa x + (-1) * fb x,?_,?_⟩
    . convert hfa.total (hfb.scale (-1)) using 1 <;> simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul] <;> ring
    . change den env a = den env b at c;linarith
private lemma valNZ_neg {env:List Int} {sh:Nat} {r:R}(d:rden env r)(c:isEq r = true) :
    CanZ env ((2:Int) ^ sh) ((valNZ sh r).n - (valNZ sh r).p) (valNZ sh r).r:=by
  cases r with
  | le _ _ | lt _ _ | ge _ _ | gt _ _=>cases c
  | eq a b =>
    obtain ⟨fa,hfa,eva⟩:=evNZ_fits env sh a;obtain ⟨fb,hfb,evb⟩:=evNZ_fits env sh b
    dsimp only[valNZ];cases h1:evNZ sh a;cases h2:evNZ sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine ⟨fun x=>fb x + (-1) * fa x,?_,?_⟩
    . convert hfb.total (hfa.scale (-1)) using 1 <;> simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul] <;> ring
    . change den env a = den env b at d;linarith
private lemma CanZ_add {env:List Int} {B:Int} {p a b k d c e:Nat}(f:CanZ env B ((p:Int) - a) b)(g:CanZ env B ((d:Int) - c) e) :
    CanZ env B (((Nat.add p (Nat.mul k d) : Nat) : Int) - (Nat.add a (Nat.mul k c) : Nat))
      (Nat.add b (Nat.mul k e) : Nat):=by obtain ⟨fc,hfc,ufc⟩:=f;obtain ⟨fr,hfr,ufr⟩:=g;refine ⟨fun x=>fc x + (k:Int) * fr x,?_,?_⟩;{convert hfc.total (hfr.scale (k:Int)) using 1;{simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring};{simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg k)]}};{exact add_nonpos ufc (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ufr)}
private def overNatZ (c b a m:Nat) : Bool :=
  Nat.ble (Nat.add a 1) b && Nat.ble (Nat.add m b) (Nat.add a c)
private lemma overNatZ_sound {env:List Int} {sh b a m:Nat}(i:CanZ env ((2:Int) ^ sh) ((b:Int) - a) m)(c:overNatZ (Nat.sub (Nat.shiftLeft 1 sh) 1) b a m = true) : False:=by
  have h : (0:Int) < (2:Int) ^ sh:=by positivity
  have k : ((Nat.sub (Nat.shiftLeft 1 sh) 1:Nat) : Int) = (2:Int) ^ sh - 1:=by
    have h1 : 1 <= (1 <<< sh:Nat):=by rw[Nat.shiftLeft_eq,one_mul];exact Nat.one_le_two_pow
    change (((1 <<< sh) - 1:Nat) : Int) = (2:Int) ^ sh - 1;rw[Nat.cast_sub h1,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  obtain ⟨f,hf,uf⟩:=i;unfold overNatZ at c;simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at c;have g : (0:Int) < (b:Int) - a:=by omega
  have d : (m:Int) + |(b:Int) - a| < (2:Int) ^ sh:=by rw[abs_of_pos g];omega
  have j:=hf.total ((FitsZ.atom ((2:Int) ^ sh) ((b:Int) - a)).scale (-1));have e:=j.zero h (by simpa [abs_neg,abs_one] using d) (by ring) (zinputs env)
  simp only[zinputs,mul_one] at e;linarith
private noncomputable def runNZ (sh b:Nat)(c:List R) : List Int -> Nat -> Nat -> Nat -> Bool :=
  @List.rec R (fun _=>List Int -> Nat -> Nat -> Nat -> Bool)
    (fun _ vp vn m=>overNatZ b vp vn m)
    (fun r _ ih ws vp vn m =>
      @List.casesOn Int (fun _=>Bool) ws (overNatZ b vp vn m) fun w ws' =>
        @Int.casesOn (fun _=>Bool) w
          (fun k=>@Bool.casesOn (fun _=>Bool) (Nat.beq k 0)
            (@ZN3.casesOn (fun _=>Bool) (valNZ sh r) fun rp rn rr =>
              ih ws' (Nat.add vp (Nat.mul k rp)) (Nat.add vn (Nat.mul k rn)) (Nat.add m (Nat.mul k rr)))
            (ih ws' vp vn m))
          (fun k=>@Bool.casesOn (fun _=>Bool) (isEq r) false
            (let a:=Nat.succ k
             @ZN3.casesOn (fun _=>Bool) (valNZ sh r) fun rp rn rr =>
               ih ws' (Nat.add vp (Nat.mul a rn)) (Nat.add vn (Nat.mul a rp)) (Nat.add m (Nat.mul a rr)))))
    c
private lemma runNZ_sound {env:List Int} {sh:Nat} :
    ∀ (rs:List R)(ws:List Int)(vp vn m:Nat),
      All env rs -> CanZ env ((2:Int) ^ sh) ((vp:Int) - vn) m ->
      runNZ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws vp vn m = true -> False
  | [],_,vp,vn,m,_,hc,hok=>overNatZ_sound hc hok
  | _ :: _,[],vp,vn,m,_,hc,hok=>overNatZ_sound hc hok
  | r :: rs,w :: ws,vp,vn,m,⟨hr,hrs⟩,hc,hok=>by
    cases w with
    | ofNat k =>
      change (@Bool.casesOn (fun _=>Bool) (Nat.beq k 0)
        (@ZN3.casesOn (fun _=>Bool) (valNZ sh r) fun rp rn rr =>
          runNZ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws (Nat.add vp (Nat.mul k rp)) (Nat.add vn (Nat.mul k rn)) (Nat.add m (Nat.mul k rr)))
        (runNZ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws vp vn m)) = true at hok
      cases hk:Nat.beq k 0 with
      | true=>rw[hk] at hok;exact runNZ_sound rs ws vp vn m hrs hc hok
      | false =>
        rw[hk] at hok;have a:=valNZ_pos (sh:=sh) hr
        cases hv:valNZ sh r with
        | mk rp rn rr =>
          rw[hv] at hok a;exact runNZ_sound rs ws _ _ _ hrs (CanZ_add hc a) hok
    | negSucc k =>
      change (@Bool.casesOn (fun _=>Bool) (isEq r) false
        (let b:=Nat.succ k
         @ZN3.casesOn (fun _=>Bool) (valNZ sh r) fun rp rn rr =>
           runNZ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws (Nat.add vp (Nat.mul b rn)) (Nat.add vn (Nat.mul b rp)) (Nat.add m (Nat.mul b rr)))) = true at hok
      cases heq:isEq r with
      | false=>rw[heq] at hok;cases hok
      | true =>
        rw[heq] at hok;dsimp only at hok
        have a:=valNZ_neg (sh:=sh) hr heq
        cases hv:valNZ sh r with
        | mk rp rn rr =>
          rw[hv] at hok a;exact runNZ_sound rs ws _ _ _ hrs (CanZ_add hc a) hok
def shB (n:Nat) : Nat :=
  if n <= 10 then 31 else if 22 <= n then 25 else 56
noncomputable def okC (n:Nat)(c:C) : Bool :=
  let sh:=shB n
  @C.casesOn (fun _=>Bool) c (fun rs ws=>runNZ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws 0 0 0)
noncomputable def allOk (n:Nat)(a:List C) : Bool :=
  @List.rec C (fun _=>Bool) true (fun c _ ih=>okC n c && ih) a
def dflt:C:=⟨[.le (.k 1) (.k 0)],[1]⟩
@[reducible] noncomputable def getC (cs:List C)(i:Nat) : C :=
  @List.rec C (fun _=>Nat -> C) (fun _=>dflt)
    (fun c _ ih i=>@Nat.casesOn (fun _=>C) i c (fun j=>ih j)) cs i
lemma uAwN (B:Int)(m:Nat) : ∀ p:Int,isGeo B p (geoList B m p) = true:=by
  induction m with
  | zero=>intro p;rfl
  | succ m ih =>
    intro p
    show (decide (p = p) && isGeo B (Int.mul p B) (geoList B m (Int.mul p B))) = true
    rw[ih];simp
lemma okC_dflt (n:Nat) : okC n dflt = true:=by unfold okC shB dflt;split_ifs <;> rfl
lemma okC_getC (n:Nat) : ∀ (cs:List C)(i:Nat),allOk n cs = true -> okC n (getC cs i) = true
  | [],_,_=>okC_dflt n
  | c :: cs,i,h=>by
    have a : (okC n c && allOk n cs) = true:=h;rw[Bool.and_eq_true] at a
    cases i with
    | zero=>exact a.1
    | succ j=>exact okC_getC n cs j a.2
lemma refuteC (env:List Int)(n:Nat)(a:List C)(h:allOk n a = true)(i:Nat)(c:All env (getC a i).rs)(_hlen:env.length = n) : False:=by
  have b:=okC_getC n a i h
  revert c b
  cases getC a i with
  | mk rs ws =>
    intro c b;exact runNZ_sound rs ws 0 0 0 c ⟨fun _=>0,.done le_rfl,le_rfl⟩ b
def shW (k:Nat) : Nat :=
  match k with
  | 0=>56
  | 1=>120
  | 2=>192
  | 3=>280
  | _=>400
noncomputable def okCW (k:Nat)(c:C) : Bool :=
  let sh:=shW k
  @C.casesOn (fun _=>Bool) c (fun rs ws=>runNZ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws 0 0 0)
noncomputable def allOkW (k:Nat)(a:List C) : Bool :=
  @List.rec C (fun _=>Bool) true (fun c _ ih=>okCW k c && ih) a
lemma okCW_dflt (k:Nat) : okCW k dflt = true:=by unfold okCW shW dflt;rcases k with _ | _ | _ | _ | _ <;> rfl
lemma okCW_getC (k:Nat) : ∀ (cs:List C)(i:Nat),allOkW k cs = true -> okCW k (getC cs i) = true
  | [],_,_=>okCW_dflt k
  | c :: cs,i,h=>by
    have a : (okCW k c && allOkW k cs) = true:=h;rw[Bool.and_eq_true] at a
    cases i with
    | zero=>exact a.1
    | succ j=>exact okCW_getC k cs j a.2
lemma refuteCW (env:List Int)(k:Nat)(a:List C)(h:allOkW k a = true)(i:Nat)(c:All env (getC a i).rs) : False:=by
  have b:=okCW_getC k a i h
  revert c b
  cases getC a i with
  | mk rs ws =>
    intro c b;exact runNZ_sound rs ws 0 0 0 c ⟨fun _=>0,.done le_rfl,le_rfl⟩ b
end FastOKC
@[reducible] noncomputable def ApplyRows (env:List Int)(rs:List R) : Prop :=
  @List.rec R (fun _=>Prop) False (fun r _ ih=>rden env r -> ih) rs
lemma curryRows (env:List Int)(a:List R)(b:All env a -> False) :
    ApplyRows env a:=by
  induction a with
  | nil=>exact b True.intro
  | cons r a ih =>
    change rden env r -> ApplyRows env a;exact fun h=>ih (fun rest=>b ⟨h,rest⟩)
lemma applyC (env:List Int)(n:Nat)(a:List C)(h:allOk n a = true)(i:Nat)(b:env.length = n) : ApplyRows env (getC a i).rs :=
  curryRows env _ (fun hs=>refuteC env n a h i hs b)
lemma applyCW (env:List Int)(k:Nat)(a:List C)(h:allOkW k a = true)(i:Nat) :
    ApplyRows env (getC a i).rs :=
  curryRows env _ (fun hs=>refuteCW env k a h i hs)
lemma f1 {x0:Int} {a:List C}(h:allOk 1 a = true)(i:Nat) :
    ApplyRows [x0] (getC a i).rs :=
  applyC [x0] 1 a h i rfl
lemma f2 {x0 x1:Int} {a:List C}(h:allOk 2 a = true)(i:Nat) :
    ApplyRows [x0,x1] (getC a i).rs :=
  applyC [x0,x1] 2 a h i rfl
lemma f3 {x0 x1 x2:Int} {a:List C}(h:allOk 3 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2] (getC a i).rs :=
  applyC [x0,x1,x2] 3 a h i rfl
lemma f4 {x0 x1 x2 x3:Int} {a:List C}(h:allOk 4 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3] (getC a i).rs :=
  applyC [x0,x1,x2,x3] 4 a h i rfl
lemma f5 {x0 x1 x2 x3 x4:Int} {a:List C}(h:allOk 5 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4] 5 a h i rfl
lemma f6 {x0 x1 x2 x3 x4 x5:Int} {a:List C}(h:allOk 6 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5] 6 a h i rfl
lemma f7 {x0 x1 x2 x3 x4 x5 x6:Int} {a:List C}(h:allOk 7 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6] 7 a h i rfl
lemma f8 {x0 x1 x2 x3 x4 x5 x6 x7:Int} {a:List C}(h:allOk 8 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7] 8 a h i rfl
lemma f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8:Int} {a:List C}(h:allOk 9 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8] 9 a h i rfl
lemma f10 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int} {a:List C}(h:allOk 10 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] 10 a h i rfl
lemma f11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int} {a:List C}(h:allOk 11 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] 11 a h i rfl
lemma f12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int} {a:List C}(h:allOk 12 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] 12 a h i rfl
lemma f13 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int} {a:List C}(h:allOk 13 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] 13 a h i rfl
lemma f14 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int} {a:List C}(h:allOk 14 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] 14 a h i rfl
lemma f15 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int} {a:List C}(h:allOk 15 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] 15 a h i rfl
lemma f16 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int} {a:List C}(h:allOk 16 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] 16 a h i rfl
lemma f17 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int} {a:List C}(h:allOk 17 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] 17 a h i rfl
lemma f18 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int} {a:List C}(h:allOk 18 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] 18 a h i rfl
lemma f19 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:Int} {a:List C}(h:allOk 19 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18] 19 a h i rfl
lemma f20 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:Int} {a:List C}(h:allOk 20 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19] 20 a h i rfl
lemma f21 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:Int} {a:List C}(h:allOk 21 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20] 21 a h i rfl
lemma f22 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:Int} {a:List C}(h:allOk 22 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] 22 a h i rfl
lemma f23 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22:Int} {a:List C}(h:allOk 23 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22] 23 a h i rfl
lemma f24 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23:Int} {a:List C}(h:allOk 24 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] 24 a h i rfl
lemma f25 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24:Int} {a:List C}(h:allOk 25 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] 25 a h i rfl
lemma f26 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25:Int} {a:List C}(h:allOk 26 a = true)(i:Nat) :
    ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25] (getC a i).rs :=
  applyC [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25] 26 a h i rfl
