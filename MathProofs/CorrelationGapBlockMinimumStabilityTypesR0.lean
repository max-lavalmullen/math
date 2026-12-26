import Mathlib
namespace MathProofs.CorrelationGapBlockMinimumGrid.R0Types
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
def excluded (m:ℕ)(p:ℕ×ℕ×ℕ):Prop := (p.1 + 0 = 0*m + 0 ∧ p.2.1 + 1 = 3*m + 0 ∧ p.2.2 + 1 = 3*m + 0) ∨ (p.1 + 0 = 0*m + 0 ∧ p.2.1 + 0 = 3*m + 0 ∧ p.2.2 + 0 = 3*m + 0) ∨ (p.1 + 1 = 1*m + 0 ∧ p.2.1 + 0 = 1*m + 0 ∧ p.2.2 + 0 = 1*m + 0) ∨ (p.1 + 0 = 1*m + 0 ∧ p.2.1 + 0 = 1*m + 0 ∧ p.2.2 + 0 = 1*m + 0)
def neighborTypes (m x y z:ℕ):Prop := (x + 0 = 0*m + 0 ∧ y + 1 = 3*m + 0 ∧ z + 0 = 3*m + 0) ∨ (x + 0 = 0*m + 0 ∧ y + 2 = 3*m + 0 ∧ z + 1 = 3*m + 0) ∨ (x + 0 = 0*m + 0 ∧ y + 2 = 3*m + 0 ∧ z + 2 = 3*m + 0) ∨ (x + 0 = 0*m + 0 ∧ y + 2 = 3*m + 0 ∧ z + 0 = 3*m + 0) ∨ (x + 0 = 0*m + 1 ∧ y + 1 = 3*m + 0 ∧ z + 1 = 3*m + 0) ∨ (x + 0 = 0*m + 1 ∧ y + 1 = 3*m + 0 ∧ z + 0 = 3*m + 0) ∨ (x + 0 = 0*m + 1 ∧ y + 2 = 3*m + 0 ∧ z + 1 = 3*m + 0) ∨ (x + 0 = 0*m + 1 ∧ y + 2 = 3*m + 0 ∧ z + 2 = 3*m + 0) ∨ (x + 0 = 0*m + 1 ∧ y + 2 = 3*m + 0 ∧ z + 0 = 3*m + 0) ∨ (x + 0 = 0*m + 1 ∧ y + 0 = 3*m + 0 ∧ z + 0 = 3*m + 0) ∨ (x + 0 = 1*m + 1 ∧ y + 0 = 1*m + 1 ∧ z + 0 = 1*m + 1) ∨ (x + 1 = 1*m + 0 ∧ y + 0 = 1*m + 1 ∧ z + 0 = 1*m + 1) ∨ (x + 1 = 1*m + 0 ∧ y + 1 = 1*m + 0 ∧ z + 0 = 1*m + 1) ∨ (x + 1 = 1*m + 0 ∧ y + 1 = 1*m + 0 ∧ z + 1 = 1*m + 0) ∨ (x + 1 = 1*m + 0 ∧ y + 1 = 1*m + 0 ∧ z + 0 = 1*m + 0) ∨ (x + 1 = 1*m + 0 ∧ y + 0 = 1*m + 0 ∧ z + 0 = 1*m + 1) ∨ (x + 2 = 1*m + 0 ∧ y + 0 = 1*m + 1 ∧ z + 0 = 1*m + 1) ∨ (x + 2 = 1*m + 0 ∧ y + 1 = 1*m + 0 ∧ z + 0 = 1*m + 1) ∨ (x + 2 = 1*m + 0 ∧ y + 1 = 1*m + 0 ∧ z + 1 = 1*m + 0) ∨ (x + 2 = 1*m + 0 ∧ y + 1 = 1*m + 0 ∧ z + 0 = 1*m + 0) ∨ (x + 2 = 1*m + 0 ∧ y + 0 = 1*m + 0 ∧ z + 0 = 1*m + 1) ∨ (x + 2 = 1*m + 0 ∧ y + 0 = 1*m + 0 ∧ z + 0 = 1*m + 0) ∨ (x + 0 = 1*m + 0 ∧ y + 0 = 1*m + 1 ∧ z + 0 = 1*m + 1) ∨ (x + 0 = 1*m + 0 ∧ y + 0 = 1*m + 0 ∧ z + 0 = 1*m + 1)
theorem neighbor_type0 (m x y z i j k:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z))
    (e:i + 0 = 0*m + 0 ∧ j + 1 = 3*m + 0 ∧ k + 1 = 3*m + 0)
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):neighborTypes m x y z:=by
  rcases e with ⟨ei,ej,ek⟩
  have X: x + 1 = 0*m + 0 ∨ x + 0 = 0*m + 0 ∨ x + 0 = 0*m + 1:=by omega
  have Y: y + 2 = 3*m + 0 ∨ y + 1 = 3*m + 0 ∨ y + 0 = 3*m + 0:=by omega
  have Z: z + 2 = 3*m + 0 ∨ z + 1 = 3*m + 0 ∨ z + 0 = 3*m + 0:=by omega
  rcases X with X|X|X <;> rcases Y with Y|Y|Y <;> rcases Z with Z|Z|Z
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))
  · exact Or.inr (Or.inl (⟨X,Y,Z⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inl (⟨X,Y,Z⟩)
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))
theorem neighbor_type1 (m x y z i j k:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z))
    (e:i + 0 = 0*m + 0 ∧ j + 0 = 3*m + 0 ∧ k + 0 = 3*m + 0)
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):neighborTypes m x y z:=by
  rcases e with ⟨ei,ej,ek⟩
  have X: x + 1 = 0*m + 0 ∨ x + 0 = 0*m + 0 ∨ x + 0 = 0*m + 1:=by omega
  have Y: y + 1 = 3*m + 0 ∨ y + 0 = 3*m + 0 ∨ y + 0 = 3*m + 1:=by omega
  have Z: z + 1 = 3*m + 0 ∨ z + 0 = 3*m + 0 ∨ z + 0 = 3*m + 1:=by omega
  rcases X with X|X|X <;> rcases Y with Y|Y|Y <;> rcases Z with Z|Z|Z
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inl (⟨X,Y,Z⟩)
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
theorem neighbor_type2 (m x y z i j k:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z))
    (e:i + 1 = 1*m + 0 ∧ j + 0 = 1*m + 0 ∧ k + 0 = 1*m + 0)
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):neighborTypes m x y z:=by
  rcases e with ⟨ei,ej,ek⟩
  have X: x + 2 = 1*m + 0 ∨ x + 1 = 1*m + 0 ∨ x + 0 = 1*m + 0:=by omega
  have Y: y + 1 = 1*m + 0 ∨ y + 0 = 1*m + 0 ∨ y + 0 = 1*m + 1:=by omega
  have Z: z + 1 = 1*m + 0 ∨ z + 0 = 1*m + 0 ∨ z + 0 = 1*m + 1:=by omega
  rcases X with X|X|X <;> rcases Y with Y|Y|Y <;> rcases Z with Z|Z|Z
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨X,Y,Z⟩)))))))))))))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))))))))))))
theorem neighbor_type3 (m x y z i j k:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z))
    (e:i + 0 = 1*m + 0 ∧ j + 0 = 1*m + 0 ∧ k + 0 = 1*m + 0)
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):neighborTypes m x y z:=by
  rcases e with ⟨ei,ej,ek⟩
  have X: x + 1 = 1*m + 0 ∨ x + 0 = 1*m + 0 ∨ x + 0 = 1*m + 1:=by omega
  have Y: y + 1 = 1*m + 0 ∨ y + 0 = 1*m + 0 ∨ y + 0 = 1*m + 1:=by omega
  have Z: z + 1 = 1*m + 0 ∨ z + 0 = 1*m + 0 ∨ z + 0 = 1*m + 1:=by omega
  rcases X with X|X|X <;> rcases Y with Y|Y|Y <;> rcases Z with Z|Z|Z
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨X,Y,Z⟩)))))))))))))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))))))))))))))
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exfalso
    simp only [excluded] at out
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨X,Y,Z⟩)))))))))))
theorem neighbor_type (m x y z i j k:ℕ)(hm:3≤ m)(xy:x≤ y)(yz:y≤ z)(zL:z≤ 3*m+0)(out:¬excluded m (x,y,z))(e:excluded m (i,j,k))
    (xi:x≤ i+1)(ix:i≤ x+1)(yj:y≤ j+1)(jy:j≤ y+1)(zk:z≤ k+1)(kz:k≤ z+1):neighborTypes m x y z:=by
  rcases e with e|e|e|e
  · exact neighbor_type0 m x y z i j k hm xy yz zL out e xi ix yj jy zk kz
  · exact neighbor_type1 m x y z i j k hm xy yz zL out e xi ix yj jy zk kz
  · exact neighbor_type2 m x y z i j k hm xy yz zL out e xi ix yj jy zk kz
  · exact neighbor_type3 m x y z i j k hm xy yz zL out e xi ix yj jy zk kz
#print axioms neighbor_type
end MathProofs.CorrelationGapBlockMinimumGrid.R0Types
