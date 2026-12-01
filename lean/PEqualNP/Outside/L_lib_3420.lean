import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3420_aux

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Sig (X : Type*) := X → Bool
def combine {X : Type*} (op : Bool) (a b : Sig X) : Sig X :=
  fun x=>if op then a x && b x else a x || b x

inductive Steps {X : Type*} (start : List (Sig X)) : ℕ → List (Sig X) → Prop where
  | nil : Steps start 0 start
  | snoc {k bank a b} (prior : Steps start k bank) (op : Bool) (ha : a∈bank) (hb : b∈bank) :
      Steps start (k+1) (combine op a b :: bank)

def Built {X : Type*} (start : List (Sig X)) (cap : ℕ) (outputs : List (Sig X)) : Prop :=
  ∃ k≤cap,∃ bank,Steps start k bank ∧ outputs⊆bank

variable {X : Type*} {A B D H : List (Sig X)} {i j k : ℕ}
theorem Steps.keep (s : Steps A k B) : A⊆B := by
  induction s with
  | nil => exact List.Subset.refl _
  | snoc _ _ _ _ ih => exact List.subset_cons_of_subset _ ih

theorem Steps.replay (s : Steps A k B) {A' : List (Sig X)} (sub : A⊆A') :
    ∃ B',Steps A' k B' ∧ B⊆B' := by
  induction s with
  | nil => exact ⟨A',.nil,sub⟩
  | snoc _ op ha hb ih =>
    obtain ⟨tail,p,h⟩:=ih
    exact ⟨_,p.snoc op (h ha) (h hb),List.cons_subset_cons _ h⟩

theorem Steps.append (p : Steps A i B) (s : Steps B j D) : Steps A (i+j) D := by
  induction s with
  | nil => simpa using p
  | snoc _ op ha hb ih => exact ih.snoc op ha hb

theorem Built.free (sub : B⊆A) : Built A 0 B := ⟨0,le_rfl,A,.nil,sub⟩
theorem Built.cost (h : Built A i B) (le : i≤j) : Built A j B := by
  obtain ⟨k,lk,a,s,inc⟩:=h;exact ⟨k,lk.trans le,a,s,inc⟩
theorem Built.select (h : Built A i B) (sub : D⊆B) : Built A i D := by
  obtain ⟨k,lk,a,s,inc⟩:=h;exact ⟨k,lk,a,s,List.Subset.trans sub inc⟩
theorem Built.widen (h : Built A i B) (sub : A⊆D) : Built D i B := by
  obtain ⟨k,lk,a,s,inc⟩:=h
  obtain ⟨a',p,incl⟩:=s.replay sub
  exact ⟨k,lk,a',p,List.Subset.trans inc incl⟩

theorem Built.seq (h : Built A i B) (g : Built (B++A) j D) : Built A (i+j) D := by
  obtain ⟨r,lr,old,p,x⟩:=h;obtain ⟨s,ls,new,q,y⟩:=g
  obtain ⟨new',q',z⟩:=q.replay (List.append_subset.mpr ⟨x,p.keep⟩)
  exact ⟨r+s,Nat.add_le_add lr ls,_,p.append q',List.Subset.trans y z⟩

theorem Built.combine (h : Built A i B) (g : Built A j D) : Built A (i+j) (B++D) := by
  obtain ⟨r,lr,old,p,x⟩:=h;obtain ⟨s,ls,new,q,y⟩:=g
  obtain ⟨new',q',z⟩:=q.replay p.keep
  exact ⟨r+s,Nat.add_le_add lr ls,_,p.append q',List.append_subset.mpr ⟨List.Subset.trans x q'.keep,List.Subset.trans y z⟩⟩

theorem Built.gate {a b : Sig X} (op : Bool) (ha : a∈A) (hb : b∈A) : Built A 1 [BandTransfer.combine op a b] :=
  ⟨1,le_rfl,_,Steps.nil.snoc op ha hb,by simp⟩

theorem Built.collect {ι : Type*} (indices : List ι) (F : ι→List (Sig X))
    (build : ∀ t∈indices,Built A k (F t)) : Built A (indices.length*k) (indices.flatMap F) := by
  induction indices with
  | nil => simpa using (Built.free (A:=A) (List.nil_subset A))
  | cons a as ih =>
    have head:=build a (List.mem_cons_self ..)
    have tail:=ih (fun t ht=>build t (List.mem_cons_of_mem a ht))
    simpa [Nat.succ_mul,Nat.add_comm] using head.combine tail

theorem Built.withStart {A D : List (Sig X)} {k} (p : Built A k D) : Built A k (D++A) := by
  obtain ⟨r,le,B,s,sub⟩:=p;exact ⟨r,le,B,s,List.append_subset.mpr ⟨sub,s.keep⟩⟩
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Input (n : ℕ) := Fin n → Bool
def zero {X : Type*} : Sig X := fun _=>false
def one {X : Type*} : Sig X := fun _=>true
def input {n} (i : Fin n) : Sig (Input n) := fun x=>x i
def basis (n : ℕ) : List (Sig (Input n)) := zero :: one :: (List.finRange n).map input
theorem zeroMem (n) : zero∈basis n := by simp [basis]
theorem oneMem (n) : one∈basis n := by simp [basis]
theorem inputMem {n} (i : Fin n) : input i∈basis n := by simp [basis]

def wires {n} (gs : List Gate) (x : Input n) := (Circuit.mk gs 0).wires (List.ofFn x)
theorem wiresSnoc {n} (gs : List Gate) (g : Gate) (x : Input n) :
    wires (gs++[g]) x=wires gs x++[g.op.eval (g.inputs.map (fun i=>(wires gs x).getD i false))] := by
  simp [wires,Circuit.wires]
theorem wiresLength {n} (gs : List Gate) (x : Input n) : (wires gs x).length=n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires,Circuit.wires]
  | append_singleton _ _ ih => simp [wiresSnoc,ih,Nat.add_assoc]
def realizes {n} (gs : List Gate) (f : Sig (Input n)) :=
  ∃ w<n+gs.length,∀ x,(wires gs x).getD w false=f x
theorem oldWire {n} {gs : List Gate} {f : Sig (Input n)} (h : realizes gs f) (g : Gate) :
    realizes (gs++[g]) f := by
  obtain ⟨w,lt,correct⟩:=h
  refine ⟨w,by simp;omega, fun x=>?_⟩
  rw [wiresSnoc,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rwa [wiresLength]),←List.getD_eq_getElem?_getD]
  exact correct x
theorem lastWire {n} (gs : List Gate) (g : Gate) :
    realizes (gs++[g]) (fun x : Input n=>g.op.eval (g.inputs.map (fun i=>(wires gs x).getD i false))) := by
  refine ⟨n+gs.length,by simp,fun x=>?_⟩
  rw [wiresSnoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_eq (wiresLength gs x)),wiresLength]
  simp
def legal (gs : List Gate) := Monotone2 (Circuit.mk gs 0)
theorem legalSnoc {gs} (h : legal gs) {g} (hg : g.op∈({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2) :
    legal (gs++[g]) := by
  intro v hv
  rcases List.mem_append.mp hv with old|new
  · exact h v old
  · simpa only [List.mem_singleton.mp new] using hg

theorem physicalSteps {n k} {B : List (Sig (Input n))} (s : Steps (basis n) k B) :
    ∃ gs : List Gate,legal gs ∧ gs.length=2+k ∧ ∀ f∈B,realizes gs f := by
  induction s with
  | nil =>
    let low : Gate := ⟨.or,[]⟩
    let high : Gate := ⟨.and,[]⟩
    refine ⟨[low,high],?_,rfl,?_⟩
    · intro g hg
      change g∈[low,high] at hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl <;> simp [low,high]
    · intro f hf
      simp only [basis,List.mem_cons,List.mem_map] at hf
      rcases hf with rfl|rfl|⟨i,_,rfl⟩
      · exact oldWire (lastWire [] low (n:=n)) high
      · exact lastWire [low] high
      · apply oldWire (gs:=[low]) _ high
        apply oldWire (gs:=[]) _ low
        exact ⟨i.val,by simpa using i.isLt,fun x=>by simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,input]⟩
  | @snoc k bank a b earlier op ha hb ih =>
    obtain ⟨gs,law,nG,holds⟩:=ih
    obtain ⟨u,hu,au⟩:=holds a ha
    obtain ⟨v,hv,bv⟩:=holds b hb
    let g : Gate := ⟨if op then .and else .or,[u,v]⟩
    refine ⟨gs++[g],legalSnoc law (by cases op <;> simp [g]),by simp [nG,Nat.add_assoc],?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|old
    · have h:=lastWire (n:=n) gs g
      convert h using 1
      funext x
      have ueq:=au x; have veq:=bv x
      simp only [List.getD_eq_getElem?_getD] at ueq veq
      cases op <;> simp [g,combine,GateOp.eval,ueq,veq]
    · exact oldWire (holds _ old) g

theorem toCircuit {n cap} {f : Sig (Input n)} (b : Built (basis n) cap [f]) :
    ∃ C : Circuit,Monotone2 C ∧ C.size≤cap+2 ∧ ∀ x,C.eval (List.ofFn x)=f x := by
  obtain ⟨k,lk,bank,steps,sub⟩:=b
  obtain ⟨gs,leg,len,all⟩:=physicalSteps steps
  obtain ⟨w,_,works⟩:=all f (sub (List.mem_singleton_self _))
  exact ⟨⟨gs,w⟩,leg,by change gs.length≤cap+2;omega,works⟩
end BandTransfer

namespace BandTransfer
variable {X : Type*}
def count (L : List (Sig X)) (x : X) := (L.filter (fun f=>f x)).length
def threshold (L : List (Sig X)) (k : ℕ) : Sig X := fun x=>decide (k≤count L x)
def table (L : List (Sig X)) := (List.range (L.length+1)).map (threshold L)
theorem countLe (L : List (Sig X)) (x) : count L x≤L.length := List.length_filter_le ..
theorem thresholdZero (L : List (Sig X)) : threshold L 0=one := by funext x;simp [threshold,one]
theorem thresholdLarge {L : List (Sig X)} {k} (h : L.length<k) : threshold L k=zero := by
  funext x;simp [threshold,zero,show ¬k≤count L x from by have:=countLe L x;omega]
theorem thresholdStep (a : Sig X) (L : List (Sig X)) (j : ℕ) :
    threshold (a::L) (j+1)=combine false (threshold L (j+1)) (combine true a (threshold L j)) := by
  funext x
  change decide (j+1≤count (a::L) x)=(decide (j+1≤count L x) || (a x && decide (j≤count L x)))
  cases hx : a x with
  | false =>
    have eq : count (a::L) x=count L x := by simp [count,hx]
    simp [eq]
  | true =>
    have eq : count (a::L) x=count L x+1 := by simp [count,hx]
    by_cases yes : j≤count L x
    · simp [eq,yes]
    · have too : ¬j+1≤count L x := by omega
      simp [eq,yes,too]

theorem thresholdIn {L A : List (Sig X)} (t : table L⊆A) (z : zero∈A) (j : ℕ) : threshold L j∈A := by
  by_cases h : j≤L.length
  · exact t (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
  · rwa [thresholdLarge (Nat.lt_of_not_ge h)]
theorem Built.andOr {A : List (Sig X)} {a b c : Sig X} (ha : a∈A) (hb : b∈A) (hc : c∈A) :
    Built A 2 [BandTransfer.combine false a (BandTransfer.combine true b c)] := by
  exact (Built.gate true hb hc).seq (Built.gate false (List.mem_append_right _ ha) (by simp))

theorem thresholdBank {A : List (Sig X)} (z : zero∈A) (o : one∈A) (L : List (Sig X)) (raw : L⊆A) :
    Built A (L.length*(L.length+1)) (table L) := by
  induction L with
  | nil =>
    have e : table ([] : List (Sig X))=[one] := by simp [table,List.range_succ,thresholdZero]
    rw [e];exact Built.free (by simpa using o)
  | cons a L ih =>
    have first:=ih (List.cons_subset.mp raw).2
    let B:=table L++A
    have tab : table L⊆B := List.subset_append_left .. 
    have old : A⊆B := List.subset_append_right ..
    have oneStep (j : ℕ) : Built B 2 [threshold (a::L) (j+1)] := by
      rw [thresholdStep]
      exact Built.andOr (thresholdIn tab (old z) _) (old ((List.cons_subset.mp raw).1)) (thresholdIn tab (old z) _)
    let I:=List.range (L.length+1)
    let F (j : ℕ):=[threshold (a::L) (j+1)]
    have new:=Built.collect I F (fun j _=>oneStep j)
    have incl : table (a::L)⊆I.flatMap F++B := by
      intro v mem;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp mem
      cases j with
      | zero => rw [thresholdZero];exact List.mem_append_right _ (old o)
      | succ j =>
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨j,List.mem_range.mpr (by have:=List.mem_range.mp hj;simp only [List.length_cons] at this;omega),List.mem_singleton_self _⟩
    have priced:=first.seq (new.withStart.select incl)
    apply priced.cost
    simp only [I,List.length_range,List.length_cons]
    nlinarith

theorem buildThreshold {A : List (Sig X)} (z : zero∈A) (o : one∈A) (L : List (Sig X)) (raw : L⊆A) (j) :
    Built A (L.length*(L.length+1)) [threshold L j] := by
  apply (thresholdBank z o L raw).withStart.select
  intro b hb; obtain rfl:=List.mem_singleton.mp hb
  exact thresholdIn (List.subset_append_left ..) (List.mem_append_right _ z) j
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {X : Type*}
abbrev Rail (X : Type*) := Sig X × Sig X
def lowRail : Rail X := (zero,one)
def highRail : Rail X := (one,zero)
def binRail (op : Bool) (a b : Rail X) : Rail X :=
  (combine op a.1 b.1,combine (!op) a.2 b.2)
def railOp (op : GateOp) (v : List (Rail X)) : Rail X :=
  match op,v with
  | .not, [] => highRail
  | .not, a::_ => a.swap
  | .and, [] => highRail
  | .and, [a] => a
  | .and, a::b::_ => binRail true a b
  | _, [] => lowRail
  | _, [a] => a
  | _, a::b::_ => binRail false a b

def emit (rs : List (Rail X)) (g : Gate) :=
  railOp g.op (g.inputs.map fun i=>rs.getD i lowRail)
def railRun (gs : List Gate) (rs : List (Rail X)) := gs.foldl (fun old g=>old++[emit old g]) rs
def boolRun (gs : List Gate) (vs : List Bool) := gs.foldl
  (fun old (g : Gate)=>old++[g.op.eval (g.inputs.map fun i=>old.getD i false)]) vs

def cmp (up sim ref : Bool) : Prop := if up then ref=true → sim=true else ref=false → sim=false
def good (up : Bool) (x : X) (a : Rail X) (v : Bool) :=
  cmp up (a.1 x) v ∧ cmp up (a.2 x) (!v)
theorem goodLow (up : Bool) (x : X) : good up x lowRail false := by cases up <;> simp [good,cmp,lowRail,highRail,one,zero]
theorem goodHigh (up : Bool) (x : X) : good up x highRail true := by cases up <;> simp [good,cmp,lowRail,highRail,one,zero]
theorem goodSwap {up x v} {a : Rail X} (h : good up x a v) : good up x a.swap (!v) := by
  simpa [good,Bool.not_not] using And.intro h.2 h.1
theorem scalarBin : ∀ (up op p q r s a b : Bool),cmp up p a ∧ cmp up q (!a) →
    cmp up r b ∧ cmp up s (!b) →
    cmp up (if op then p && r else p || r) (if op then a && b else a || b) ∧
    cmp up (if !op then q && s else q || s) (!(if op then a && b else a || b)) := by
  intro up op p q r s a b;cases up <;> cases op <;> cases a <;> cases b <;> simp [cmp] <;> (first | tauto | intro h1 h2 h3; simp_all)
theorem goodBin {up x v w} {a b : Rail X} (op : Bool) (ha : good up x a v) (hb : good up x b w) :
    good up x (binRail op a b) (if op then v && w else v || w) :=
  scalarBin up op _ _ _ _ v w ha hb

def Agree (up : Bool) (x : X) (rs : List (Rail X)) (vs : List Bool) :=
  rs.length=vs.length ∧ ∀ i,good up x (rs.getD i lowRail) (vs.getD i false)
theorem agreeAppend {up x} {rs : List (Rail X)} {vs a v} (h : Agree up x rs vs) (u : good up x a v) :
    Agree up x (rs++[a]) (vs++[v]) := by
  refine ⟨by simp [h.1],?_⟩
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases lo : i<rs.length
  · have lo' : i<vs.length:=h.1 ▸ lo
    rw [List.getElem?_append_left lo,List.getElem?_append_left lo']
    exact h.2 i
  · have le : rs.length ≤ i :=by omega
    rw [List.getElem?_append_right le,List.getElem?_append_right (h.1 ▸ le),←h.1]
    cases j : i-rs.length with
    | zero => exact u
    | succ j => simp; exact goodLow up x

def lawful (g : Gate) := g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2
theorem agreeGate {up x} {rs : List (Rail X)} {vs} (h : Agree up x rs vs) {g : Gate} (law : lawful g) :
    good up x (emit rs g) (g.op.eval (g.inputs.map fun i=>vs.getD i false)) := by
  obtain ⟨op,ins⟩:=g
  obtain ⟨ops,len⟩:=law
  change op=.and ∨ op=.or ∨ op=.not at ops
  change ins.length≤2 at len
  cases ins with
  | nil => rcases ops with rfl|rfl|rfl <;> first | exact goodHigh up x | exact goodLow up x
  | cons i tail =>
    cases tail with
    | nil => rcases ops with rfl|rfl|rfl <;>
        first | simpa [emit,railOp,GateOp.eval] using h.2 i | exact goodSwap (h.2 i)
    | cons j rest =>
      have emp : rest=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
      subst rest
      rcases ops with rfl|rfl|rfl
      · simpa [emit,railOp,GateOp.eval] using goodBin true (h.2 i) (h.2 j)
      · simpa [emit,railOp,GateOp.eval] using goodBin false (h.2 i) (h.2 j)
      · exact goodSwap (h.2 i)

theorem agreeRun {up x} (gs : List Gate) (law : ∀ g∈gs,lawful g) {rs : List (Rail X)} {vs} (h : Agree up x rs vs) :
    Agree up x (railRun gs rs) (boolRun gs vs) := by
  induction gs generalizing rs vs with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun j jm=>law j (List.mem_cons_of_mem _ jm)) (agreeAppend h (agreeGate h (law g (List.mem_cons_self ..))))

def signals (rs : List (Rail X)) := rs.flatMap (fun p=>[p.1,p.2])
theorem inSignals {p : Rail X} {rs} (m : p∈rs) : p.1∈signals rs ∧ p.2∈signals rs :=
  ⟨List.mem_flatMap.mpr ⟨p,m,by simp⟩,List.mem_flatMap.mpr ⟨p,m,by simp⟩⟩
theorem pinIn {rs : List (Rail X)} {A} (z : zero∈A) (o : one∈A) (all : signals rs⊆A) (i : ℕ) :
    (rs.getD i lowRail).1∈A ∧ (rs.getD i lowRail).2∈A := by
  by_cases h : i<rs.length
  · have m : rs.getD i lowRail∈rs := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact (inSignals m).imp (fun p=>all p) (fun p=>all p)
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : rs.length ≤ i),lowRail] using And.intro z o

theorem emitBuilt {rs : List (Rail X)} {A} (z : zero∈A) (o : one∈A) (all : signals rs⊆A)
    (g : Gate) (law : lawful g) : Built A 2 [(emit rs g).1,(emit rs g).2] := by
  obtain ⟨op,ins⟩:=g;obtain ⟨ops,len⟩:=law
  change op=.and ∨ op=.or ∨ op=.not at ops
  have free (a b : Sig X) (am : a∈A) (bm : b∈A) : Built A 2 [a,b] :=
    (Built.free (by simp [am,bm])).cost (by decide : 0≤2)
  cases ins with
  | nil => rcases ops with rfl|rfl|rfl <;> first | exact free _ _ z o | exact free _ _ o z
  | cons i tail =>
    obtain ⟨p,q⟩:=pinIn z o all i
    cases tail with
    | nil => rcases ops with rfl|rfl|rfl <;> first | exact free _ _ p q | exact free _ _ q p
    | cons j rest =>
      obtain ⟨a,b⟩:=pinIn z o all j
      rcases ops with rfl|rfl|rfl
      · exact (Built.gate true p a).combine (Built.gate false q b)
      · exact (Built.gate false p a).combine (Built.gate true q b)
      · exact free _ _ q p

theorem buildRun {A : List (Sig X)} (z : zero∈A) (o : one∈A) (rs : List (Rail X)) (raw : signals rs⊆A)
    (gs : List Gate) (law : ∀ g∈gs,lawful g) : Built A (2*gs.length) (signals (railRun gs rs)) := by
  induction gs using List.reverseRecOn with
  | nil => exact Built.free raw
  | append_singleton gs g ih =>
    have old:=ih (fun j m=>law j (List.mem_append_left _ m))
    let r:=railRun gs rs
    let bank:=signals r++A
    have next:=emitBuilt (rs:=r) (A:=bank) (List.mem_append_right _ z) (List.mem_append_right _ o)
      (List.subset_append_left ..) g (law g (by simp))
    have sub : signals (r++[emit r g])⊆[(emit r g).1,(emit r g).2]++bank := by
      intro a m
      simp only [signals,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at m
      exact m.elim (fun p=>List.mem_append_right _ (List.mem_append_left _ p)) (fun p=>List.mem_append_left _ p)
    have combined:=old.seq (next.withStart.select sub)
    simpa [r,railRun,List.foldl_append,Nat.mul_add] using combined
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {X : Type*} {n : ℕ}
def shadow (C : Circuit) (v : Fin n→Rail X) : Sig X :=
  ((railRun C.gates (List.ofFn v)).getD C.output lowRail).1

theorem inputsAgree (up : Bool) (x : X) (v : Fin n→Rail X) (a : Input n)
    (h : ∀ i,good up x (v i) (a i)) : Agree up x (List.ofFn v) (List.ofFn a) := by
  refine ⟨by simp,?_⟩
  intro i;by_cases lo : i<n
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,lo] using h ⟨i,lo⟩
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,lo] using goodLow up x

theorem shadowCompare (up : Bool) (x : X) (C : Circuit) (legal : FanInTwo C) (v : Fin n→Rail X)
    (a : Input n) (h : ∀ i,good up x (v i) (a i)) : cmp up (shadow C v x) (C.eval (List.ofFn a)) :=
  ((agreeRun C.gates legal (inputsAgree up x v a h)).2 C.output).1

theorem shadowBuilt {A : List (Sig X)} (z : zero∈A) (o : one∈A) (C : Circuit) (law : FanInTwo C)
    (v : Fin n→Rail X) (ready : ∀ i,(v i).1∈A ∧ (v i).2∈A) : Built A (2*C.size) [shadow C v] := by
  have start : signals (List.ofFn v)⊆A := by
    intro t m;obtain ⟨p,pm,tp⟩:=List.mem_flatMap.mp m
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp pm
    rcases List.mem_cons.mp tp with eq|eq
    · exact eq ▸ (ready i).1
    · exact (List.mem_singleton.mp eq) ▸ (ready i).2
  apply (buildRun z o _ start C.gates law).withStart.select
  intro f fm; obtain rfl:=List.mem_singleton.mp fm
  exact (pinIn (List.mem_append_right _ z) (List.mem_append_right _ o) (List.subset_append_left ..) C.output).1
end BandTransfer

namespace BandTransfer
variable {n : ℕ}
def ones (x : Input n) := Finset.univ.filter (fun i=>x i=true)
def raised (S : Finset (Fin n)) (x : Input n) (i : Fin n) : Bool := decide (i∈S) || x i
def outside (S : Finset (Fin n)) := (List.finRange n).map (fun i=>if i∈S then zero else input i)
theorem memOnes {x : Input n} {i} : i∈ones x ↔ x i=true := by simp [ones]
theorem raisedOnes (S : Finset (Fin n)) (x : Input n) : ones (raised S x)=ones x∪S := by
  ext i;simp [memOnes,raised,or_comm]
theorem countOutside (S : Finset (Fin n)) (x : Input n) : count (outside S) x=(ones x\S).card := by
  let p (i : Fin n) := x i=true ∧ i∉S
  have eq : ones x\S=(List.finRange n).toFinset.filter p := by ext i;simp [ones,p]
  rw [eq,List.Nodup.card_eq_countP (List.nodup_finRange n)]
  unfold count outside
  rw [←List.countP_eq_length_filter,List.countP_map]
  congr 1;funext i
  by_cases h : i∈S <;> simp [p,h,input,zero]
theorem outsideRaw (S : Finset (Fin n)) : outside S⊆basis n := by
  intro v mem;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
  split_ifs <;> first | apply zeroMem | apply inputMem
def cutoff (S : Finset (Fin n)) (j : ℕ) : Sig (Input n) := fun x=>decide (j≤(ones x\S).card)
theorem cutoffBuilt (S : Finset (Fin n)) (j : ℕ) : Built (basis n) (n*(n+1)) [cutoff S j] := by
  have eq : threshold (outside S) j=cutoff S j := by funext x;simp only [threshold,cutoff,countOutside]
  have used:=buildThreshold (zeroMem n) (oneMem n) _ (outsideRaw S) j
  rw [eq] at used
  simpa only [outside,List.length_map,List.length_finRange] using used
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {n : ℕ}
abbrev SetN (n : ℕ) := Finset (Fin n)
def positive (f : Sig (Input n)) (k top : ℕ) (S : SetN n) (x : Input n) :=
  Disjoint (ones x) S ∧ k≤(ones x).card ∧ (top<(ones x).card ∨ f x=true)
def negative (f : Sig (Input n)) (k top : ℕ) (S : SetN n) (y : Input n) :=
  S⊆ones y ∧ k≤(ones y).card ∧ (ones y).card≤top ∧ f y=false
def separates (f : Sig (Input n)) (k top : ℕ) (S : SetN n) (a : Sig (Input n)) :=
  (∀ x,positive f k top S x → a x=true) ∧ (∀ y,negative f k top S y → a y=false)
def increasing (f : Sig (Input n)) (k top : ℕ) :=
  ∀ x y,k≤(ones x).card → (ones x).card≤top → k≤(ones y).card → (ones y).card≤top →
    (∀ i,x i=true → y i=true) → f x=true → f y=true
def correct (C : Circuit) (f : Sig (Input n)) (k top : ℕ) :=
  ∀ x,k≤(ones x).card → (ones x).card≤top → C.eval (List.ofFn x)=f x

def railInputs (S : SetN n) (neg : Fin n→Sig (Input n)) (i : Fin n) : Rail (Input n) :=
  (if i∈S then one else input i,neg i)
theorem railPos (S : SetN n) (neg : Fin n→Sig (Input n)) (x : Input n) (i) :
    (railInputs S neg i).1 x=raised S x i := by by_cases h : i∈S <;> simp [railInputs,raised,one,input,h]

def negCorrect (f : Sig (Input n)) (k top : ℕ) (S : SetN n) (neg : Fin n→Sig (Input n)) :=
  (∀ x,positive f k top S x → ∀ i,raised S x i=false → neg i x=true) ∧
  (∀ y,negative f k top S y → ∀ i,y i=true → neg i y=false)

theorem positiveInsert {f : Sig (Input n)} {k top S x} (p : positive f k top S x) {i : Fin n}
    (off : raised S x i=false) : positive f k top (insert i S) x := by
  have offI : x i=false := (Bool.or_eq_false_iff.mp off).2
  refine ⟨Finset.disjoint_left.mpr ?_,p.2⟩
  intro j jm other
  rcases Finset.mem_insert.mp other with rfl|a
  · exact Bool.noConfusion (offI.symm.trans (memOnes.mp jm))
  · exact Finset.disjoint_left.mp p.1 jm a

theorem negativeInsert {f : Sig (Input n)} {k top S x} (p : negative f k top S x) {i : Fin n}
    (on : x i=true) : negative f k top (insert i S) x := ⟨Finset.insert_subset (memOnes.mpr on) p.1,p.2⟩

def overflow (S : SetN n) (top) := cutoff S (top+1-S.card)
theorem overflowIff (S : SetN n) (top) (x : Input n) :
    overflow S top x=true ↔ top<(ones (raised S x)).card := by
  rw [raisedOnes,←Finset.card_sdiff_add_card]
  change decide (_≤_)=true ↔ _
  rw [decide_eq_true_eq];omega

theorem madeSigns {C : Circuit} {f : Sig (Input n)} {k top S} (law : FanInTwo C)
    (mono : increasing f k top) (eval : correct C f k top) {neg} (spec : negCorrect f k top S neg) :
    separates f k top S (combine false (overflow S top) (shadow C (railInputs S neg))) := by
  constructor
  · intro x hx
    by_cases high : top<(ones (raised S x)).card
    · exact Bool.or_eq_true_iff.mpr (Or.inl ((overflowIff ..).mpr high))
    have bigger : (ones x).card≤(ones (raised S x)).card := by rw [raisedOnes];exact Finset.card_le_card Finset.subset_union_left
    have lower:=hx.2.1
    have init : f x=true := hx.2.2.resolve_left (by omega)
    have corr:=eval (raised S x) (by omega) (by omega)
    have yes:=mono x (raised S x) lower (by omega) (by omega) (by omega) (fun i h=>by simp [raised,h]) init
    have goodRaw (i : Fin n) : good true x (railInputs S neg i) (raised S x i) := by
      refine ⟨fun on=>(railPos ..).trans on,?_⟩
      intro on
      exact spec.1 x hx i (by simpa using on)
    exact Bool.or_eq_true_iff.mpr (Or.inr (shadowCompare true x C law _ _ goodRaw (corr.trans yes)))
  · intro y hy
    have same : raised S y=y := by
      funext i;by_cases h : i∈S
      · have yes:=memOnes.mp (hy.1 h);simp [raised,h,yes]
      · simp [raised,h]
    have off : overflow S top y=false := by
      apply Bool.eq_false_iff.mpr
      intro high;have m:=(overflowIff S top y).mp high;rw [same] at m;exact (Nat.not_lt_of_ge hy.2.2.1) m
    have goodRaw (i : Fin n) : good false y (railInputs S neg i) (y i) := by
      refine ⟨fun low=>(railPos ..).trans ((congrFun same i).trans low),?_⟩
      intro low
      exact spec.2 y hy i (by simpa using low)
    have no:=shadowCompare false y C law _ _ goodRaw ((eval _ hy.2.1 hy.2.2.1).trans hy.2.2.2)
    exact Bool.or_eq_false_iff.mpr ⟨off,no⟩

theorem leafSign {k d} {S : SetN n} (full : S.card=d) (f : Sig (Input n)) (i : Fin n) (fresh : i∉S) :
    separates f k (k+d) (insert i S) (cutoff (insert i S) k) := by
  constructor
  · intro x on
    apply decide_eq_true
    rw [Finset.sdiff_eq_self_of_disjoint on.1];exact on.2.1
  · intro y off
    apply decide_eq_false
    have h:=Finset.card_sdiff_add_card_eq_card off.1
    rw [Finset.card_insert_of_notMem fresh,full] at h
    have upper:=off.2.2.1
    omega
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {n : ℕ}
def nodeBudget (n g : ℕ) := (n+1)*(n*(n+1))+2*g+1

theorem assembleNode {C : Circuit} {f : Sig (Input n)} {k top S g cap} (law : FanInTwo C) (size : C.size≤g)
    (mono : increasing f k top) (eval : correct C f k top)
    (child : ∀ i : Fin n,i∉S → ∃ b,Built (basis n) cap [b] ∧ separates f k top (insert i S) b) :
    ∃ b,Built (basis n) (n*cap+n*(n+1)+2*g+1) [b] ∧ separates f k top S b := by
  classical
  have chooseRail (i : Fin n) : ∃ b,Built (basis n) cap [b] ∧
      (i∈S → b=zero) ∧ (i∉S → separates f k top (insert i S) b) := by
    by_cases inside : i∈S
    · exact ⟨zero,(Built.free (by simp [zeroMem])).cost (Nat.zero_le _),fun _=>rfl,fun h=>(h inside).elim⟩
    · obtain ⟨b,ready,good⟩:=child i inside
      exact ⟨b,ready,fun h=>(inside h).elim,fun _=>good⟩
  choose N made zeroAt freshAt using chooseRail
  have ok : negCorrect f k top S N := by
    constructor
    · intro x hx i off
      have fresh : i∉S := fun mem=>by simp [raised,mem] at off
      exact (freshAt i fresh).1 x (positiveInsert hx off)
    · intro y hy i on
      by_cases fixed : i∈S
      · rw [zeroAt i fixed];rfl
      · exact (freshAt i fixed).2 y (negativeInsert hy on)
  let bank:=(List.finRange n).flatMap (fun i=>[N i])
  have ns : Built (basis n) (n*cap) bank := by
    simpa only [List.length_finRange] using Built.collect (List.finRange n) (fun i=>[N i]) (fun i _=>made i)
  let topBit:=overflow S top
  have highB : Built (basis n) (n*(n+1)) [topBit] := cutoffBuilt S _
  have preload:=ns.combine highB
  let A:=(bank++[topBit])++basis n
  have given : basis n⊆A := List.subset_append_right ..
  have taps : ∀ i,((railInputs S N) i).1∈A ∧ ((railInputs S N) i).2∈A := by
    intro i;constructor
    · apply given;change (if i∈S then one else input i)∈basis n
      split_ifs <;> first | apply oneMem | apply inputMem
    · apply List.mem_append_left;apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_singleton_self _⟩
  have builtShadow:=(shadowBuilt (given (zeroMem n)) (given (oneMem n)) C law (railInputs S N) taps).cost (Nat.mul_le_mul_left 2 size)
  have hb : topBit∈A := List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have out:=builtShadow.seq (Built.gate false (List.mem_append_right _ hb) (by exact List.mem_append_left _ (List.mem_singleton_self _)))
  exact ⟨_,(preload.seq out).cost (by omega),madeSigns law mono eval ok⟩

theorem bandNodes {C : Circuit} {f : Sig (Input n)} {k d g} (law : FanInTwo C) (size : C.size≤g)
    (mono : increasing f k (k+d)) (eval : correct C f k (k+d)) (t : ℕ) (S : SetN n) (depth : S.card+t=d) :
    ∃ b,Built (basis n) ((n+1)^t*nodeBudget n g) [b] ∧ separates f k (k+d) S b := by
  induction t generalizing S with
  | zero =>
    have leaves (i : Fin n) (fresh : i∉S) := And.intro (cutoffBuilt (insert i S) k)
      (leafSign (k:=k) (by simpa using depth) f i fresh)
    obtain ⟨b,built,ok⟩:=assembleNode law size mono eval (fun i fresh=>⟨_,leaves i fresh⟩)
    refine ⟨b,built.cost ?_,ok⟩
    simp only [pow_zero,one_mul,nodeBudget,Nat.add_mul,one_mul]
    omega
  | succ t ih =>
    have children (i : Fin n) (fresh : i∉S) := ih (insert i S) (by rw [Finset.card_insert_of_notMem fresh];omega)
    obtain ⟨b,built,ok⟩:=assembleNode law size mono eval children
    refine ⟨b,built.cost ?_,ok⟩
    let K:=nodeBudget n g
    have pos : 1≤(n+1)^t := Nat.one_le_pow t _ (by omega)
    have bound : K≤(n+1)^t*K := le_trans (by simp : K≤1*K) (Nat.mul_le_mul_right K pos)
    have node : n*(n+1)+2*g+1≤K := by dsimp [K,nodeBudget];rw [Nat.add_mul,one_mul];omega
    change n*((n+1)^t*K)+n*(n+1)+2*g+1 ≤ (n+1)^(t+1)*K
    rw [pow_succ]; nlinarith only [bound,node]
end BandTransfer

end PEqualNP.Outside.L_lib_3420_aux

open PEqualNP.Outside.L_lib_3420_aux PEqualNP.Outside.L_lib_3420_aux.BandTransfer

theorem PEqualNP.Outside.L_lib_3420 : ∀ (n k d g : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ x y : Fin n → Bool, k ≤ (Finset.univ.filter (fun i => x i = true)).card → (Finset.univ.filter (fun i => x i = true)).card ≤ k + d → k ≤ (Finset.univ.filter (fun i => y i = true)).card → (Finset.univ.filter (fun i => y i = true)).card ≤ k + d →
    (∀ i, x i = true → y i = true) → f x = true → f y = true) →
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ g ∧
    ∀ x : Fin n → Bool, k ≤ (Finset.univ.filter (fun i => x i = true)).card → (Finset.univ.filter (fun i => x i = true)).card ≤ k + d → C.eval (List.ofFn x) = f x) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
    D.size ≤ (n + 1) ^ d * ((n + 2) ^ 3 + 2 * (g + d + 2)) ∧
    ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (decide (k + d < (Finset.univ.filter (fun i => x i = true)).card) || (decide (k ≤ (Finset.univ.filter (fun i => x i = true)).card) && f x)) := by
  intro n k d g f mono witness
  obtain ⟨C,law,size,eval⟩:=witness
  obtain ⟨b,build,spec⟩:=bandNodes (f:=f) (k:=k) (d:=d) law size mono eval d ∅ (by simp)
  let low:=cutoff (∅ : SetN n) k
  have prep:=build.combine (cutoffBuilt (∅ : SetN n) k)
  have step : Built (([b]++[low])++basis n) 1 [combine true low b] := Built.gate true (by simp) (by simp)
  obtain ⟨D,leg,sz,computes⟩:=toCircuit (prep.seq step)
  refine ⟨D,leg,?_,?_⟩
  · have pos : 1≤(n+1)^d := Nat.one_le_pow d _ (by omega)
    have slack : n*(n+1)+3≤(n+1)^d*(n*(n+1)+3) := by
      simpa using Nat.mul_le_mul_right (n*(n+1)+3) pos
    have fits : nodeBudget n g+(n*(n+1)+3)≤(n+2)^3+2*(g+d+2) := by
      dsimp [nodeBudget];nlinarith [Nat.zero_le (n*n)]
    have bound:=Nat.mul_le_mul_left ((n+1)^d) fits
    rw [Nat.mul_add] at bound
    omega
  · intro x
    rw [computes]
    change (low x && b x)=(decide (k+d<(ones x).card) || (decide (k≤(ones x).card) && f x))
    have floorValue : low x=decide (k≤(ones x).card) := by simp [low,cutoff]
    rw [floorValue]
    by_cases lo : k≤(ones x).card
    · by_cases hi : k+d<(ones x).card
      · have p : positive f k (k+d) ∅ x := ⟨Finset.disjoint_empty_right _,lo,Or.inl hi⟩
        simp [lo,hi,spec.1 x p]
      · cases value : f x with
        | true =>
          have p : positive f k (k+d) ∅ x := ⟨Finset.disjoint_empty_right _,lo,Or.inr value⟩
          simp [lo,hi,spec.1 x p]
        | false =>
          have p : negative f k (k+d) ∅ x := ⟨Finset.empty_subset _,lo,by omega,value⟩
          simp [lo,hi,spec.2 x p]
    · have hi : ¬k+d<(ones x).card := by omega
      simp [lo,hi]
