import OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound

/-! The arithmetic input from the Lean proof in OpenAI release 383. -/

open OAI.NumberTheory.Vojta.Geometry
namespace Erdos451

theorem release383_jacobian : Boundary.RationalLogJacobianBound :=
  Boundary.rational Jacobian.integerJacobianBound

end Erdos451
