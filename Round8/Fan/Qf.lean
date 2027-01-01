prelude
import ZeroSets

namespace ZeroSets
open Fan CutLine Classical

-- A clopen neighborhood gives a continuous separator with range {0,1}.
theorem separator {O : Opens} (T : Topology O) (D : Region)
    (h : O D) (k : O (opp D)) :
    ∃ f, Continuous O f ∧ (∀ x, D x → f x = embed 0) ∧
      (∀ x, ¬D x → f x = embed 1) ∧ ∀ x, Le (embed 0) (f x) ∧ Le (f x) (embed 1) := by
  let f (x : Pt) := if D x then embed 0 else embed 1
  have lo (x) (a : D x) : f x = embed 0 := if_pos a
  have hi (x) (a : ¬D x) : f x = embed 1 := if_neg a
  refine ⟨f,?_,lo,hi,?_⟩
  · intro V _
    apply localOpen T
    intro x b
    change V (f x) at b
    by_cases d : D x
    · refine ⟨D,h,d,fun y e => ?_⟩
      change V (f y)
      rwa [lo y e,←lo x d]
    · refine ⟨opp D,k,d,fun y e => ?_⟩
      change V (f y)
      rwa [hi y e,←hi x d]
  · have u : Le (embed 0) (embed 1) :=
      fun _ b => CutLine.trans b (by decide : (0:Rat) < 1)
    intro x
    by_cases d : D x
    · rw [lo x d]; exact ⟨fun _ b => b,u⟩
    · rw [hi x d]; exact ⟨u,fun _ b => b⟩

-- The same countable-union theorem for A and its complement supplies
-- the two witnesses required in Definition 2.12.
theorem both {O : Opens} (all : ∀ A, ZerSigma O A) : Qf O := by
  intro A
  refine ⟨all A,?_⟩
  obtain ⟨Z,h,k⟩ := all (opp A)
  refine ⟨fun i => opp (Z i),?_,?_⟩
  · intro i
    have e : opp (opp (Z i)) = Z i := funext fun _ => propext Classical.not_not
    rw [e]; exact h i
  · intro x
    exact ⟨fun a i b => (k x).mpr ⟨i,b⟩ a, fun f => byContradiction fun m =>
      (k x).mp m |>.elim fun i h => f i h⟩

-- Gabriyelyan, Osipov and Reznichenko, Problem 2.18.
theorem problem_2_18 : ∃ O : Opens, Topology O ∧ Tychonoff O ∧ Qf O ∧ ¬ Normal O := by
  obtain ⟨O,t,u,i,sep,base,amb,fail⟩ := Fan.nonnormalQ
  have T : Topology O := ⟨t,u,i⟩
  refine ⟨O,T,⟨?_,?_⟩,both ?_,fail⟩
  · intro p q ne
    obtain ⟨D,h,k,a,b⟩ := sep p q ne
    exact ⟨D,opp D,h,k,a,b,fun _ f g => g f⟩
  · intro p A closed outside
    obtain ⟨D,h,k,a,b⟩ := base (opp A) closed p outside
    obtain ⟨f,c,z,o,r⟩ := separator T D h k
    exact ⟨f,c,z p a,fun x m => o x (fun d => b x d m),r⟩
  · intro A
    obtain ⟨D,h,k⟩ := amb A
    exact ⟨fun m x => ∀ j, D m j x,fun m => clopenIntersection (D m) T (h m),k⟩

#print axioms clopenIntersection
#print axioms separator
#print axioms problem_2_18
end ZeroSets
