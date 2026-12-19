module

public import Steklov.Equations
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

/-! The closed three-manifold underlying each slice. Take the quotient of
three tori at once. The first coordinate of the involution is a free shift. -/

@[expose] public noncomputable section
open Real Set Topology Function
namespace Steklov

instance : TopologicalSpace Edge := ⊥
instance : DiscreteTopology Edge := ⟨rfl⟩
instance : Finite Edge := by
  let f : Edge → Fin 3 := fun e => match e with
    | .e12 => 0 | .e23 => 1 | .e13 => 2
  exact Finite.of_injective f (by intro i j; cases i <;> cases j <;> simp [f])

namespace Orbit

abbrev V := ℝ × ℝ × ℝ
abbrev Circle := AddCircle (2*π)
abbrev Torus := Circle × Circle × Circle
abbrev Cover := Edge × Torus

instance : Fact (0 < 2*π) := ⟨by positivity⟩

def sign (b : Bool) : Edge → Bool
  | .e12 | .e23 => b
  | .e13 => !b

def flip (b : Bool) (p : Cover) : Cover :=
  (p.1, p.2.1 + (π : Circle), (angle (sign b p.1) : Circle) - p.2.2.1, -p.2.2.2)

theorem flip_cont (b : Bool) : Continuous (flip b) :=
  continuous_fst.prodMk ((continuous_snd.fst.add continuous_const).prodMk
    (((continuous_of_discreteTopology (f := fun e => (angle (sign b e) : Circle))).comp
      continuous_fst |>.sub continuous_snd.snd.fst).prodMk continuous_snd.snd.snd.neg))

theorem twice (b : Bool) : Involutive (flip b) := by
  have h : (π : Circle) + π = 0 := by
    rw [← AddCircle.coe_add, ← two_mul, AddCircle.coe_period]
  intro p
  simp [flip, add_assoc, h]

theorem free (b : Bool) (p : Cover) : p ≠ flip b p := by
  intro he
  have h : p.2.1 = p.2.1 + (π : Circle) := congrArg (fun u : Cover => u.2.1) he
  have hn : (π : Circle) = 0 := add_eq_left.mp h.symm
  have hj := AddCircle.injOn_coe_Ico (2*π) 0
    (show π ∈ Ico 0 (0+2*π) from ⟨pi_pos.le,by linarith [pi_pos]⟩)
    (show (0:ℝ) ∈ Ico 0 (0+2*π) from ⟨le_rfl,by positivity⟩)
  exact pi_pos.ne' (hj hn)

def orbit (b : Bool) : Setoid Cover where
  r x y := x = y ∨ flip b x = y
  iseqv := {
    refl := fun _ => .inl rfl
    symm := by
      rintro x y (rfl | rfl)
      · exact .inl rfl
      · exact .inr (twice b x)
    trans := by
      rintro x y z (rfl | rfl) h
      · exact h
      rcases h with rfl | rfl
      · exact .inr rfl
      · exact .inl (twice b x).symm }

abbrev X (b : Bool) := Quotient (orbit b)
def proj (b : Bool) : Cover → X b := Quotient.mk (orbit b)

theorem proj_eq (b : Bool) (x y : Cover) : proj b x = proj b y ↔ x = y ∨ flip b x = y :=
  Quotient.eq

theorem open_proj (b : Bool) : IsOpenQuotientMap (proj b) := by
  have hq : IsQuotientMap (proj b) := isQuotientMap_quotient_mk' (s := orbit b)
  refine ⟨hq.surjective,hq.continuous,fun s hs => hq.isCoinducing.isOpen_preimage.mp ?_⟩
  have he : proj b ⁻¹' (proj b '' s) = s ∪ flip b ⁻¹' s := by
    ext x
    change (∃ y ∈ s, proj b y = proj b x) ↔ x ∈ s ∨ flip b x ∈ s
    simp [eq_comm (b := proj b x), proj_eq, and_or_left, exists_or]
  rw [he]
  exact hs.union (hs.preimage (flip_cont b))

instance (b : Bool) : T2Space (X b) := by
  rw [t2Space_iff_of_isOpenQuotientMap (open_proj b)]
  simp only [proj_eq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq ((flip_cont b).comp continuous_fst) continuous_snd)

instance (b : Bool) : SecondCountableTopology (X b) := (open_proj b).secondCountableTopology

theorem local_proj (b : Bool) : IsLocalHomeomorph (proj b) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation (free b x)
  have ho := hu.inter (hv.preimage (flip_cont b))
  refine ⟨_,ho.mem_nhds ⟨hx,hy⟩,.of_continuous_injective_isOpenMap
    ((open_proj b).continuous.comp continuous_subtypeVal) (InjOn.injective ?_)
    ((open_proj b).isOpenMap.domRestrict ho)⟩
  intro y hy z hz h
  rcases (proj_eq _ _ _).mp h with h | h
  · exact h
  · exact (disjoint_left.mp hd (h.symm ▸ hz.1) hy.2).elim

def wrap (v : V) : Torus := (v.1,v.2.1,v.2.2)
def q (b : Bool) (e : Edge) (v : V) : X b := proj b (e,wrap v)

theorem local_q (b : Bool) (e : Edge) : IsLocalHomeomorph (q b e) := by
  have hw : IsLocalHomeomorph wrap := by
    intro v
    obtain ⟨f,hf,ef⟩ := AddCircle.isLocalHomeomorph_coe (2*π) v.1
    obtain ⟨g,hg,eg⟩ := AddCircle.isLocalHomeomorph_coe (2*π) v.2.1
    obtain ⟨h,hh,eh⟩ := AddCircle.isLocalHomeomorph_coe (2*π) v.2.2
    refine ⟨f.prod (g.prod h),⟨hf,hg,hh⟩,?_⟩
    change wrap = Prod.map (⇑f) (Prod.map (⇑g) (⇑h))
    rw [← ef, ← eg, ← eh]; rfl
  have hm : IsOpenEmbedding (Prod.mk e : Torus → Cover) := by
    refine .of_continuous_injective_isOpenMap (continuous_const.prodMk continuous_id)
      (fun _ _ h => congrArg Prod.snd h) (fun s hs => ?_)
    rw [← singleton_prod]
    exact (isOpen_discrete _).prod hs
  exact (local_proj b).comp (hm.isLocalHomeomorph.comp hw)

theorem onto {b : Bool} (x : X b) : ∃ e v, q b e v = x := by
  obtain ⟨⟨e,a,c,d⟩,rfl⟩ := (open_proj b).surjective x
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective d
  exact ⟨e,(u,v,w),rfl⟩

def reflect (b : Bool) (e : Edge) (v : V) : V :=
  (v.1+π,angle (sign b e)-v.2.1,-v.2.2)

theorem flip_wrap (b : Bool) (e : Edge) (v : V) :
    flip b (e,wrap v) = (e,wrap (reflect b e v)) := by
  simp only [flip, wrap, reflect, AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_neg]

theorem q_reflect (b : Bool) (e : Edge) (v : V) : q b e (reflect b e v) = q b e v :=
  ((proj_eq _ _ _).mpr (.inr (flip_wrap _ _ _))).symm

theorem q_eq {b : Bool} {e d : Edge} {u v : V} : q b e u = q b d v ↔
    e = d ∧ (wrap u = wrap v ∨ wrap (reflect b e u) = wrap v) := by
  simp only [q,proj_eq,flip_wrap,Prod.mk.injEq,and_or_left]

end Orbit
end Steklov
