import Open.PNP
import found.Pnp86

theorem Example_proof : Open.PNP.Example :=
  (Classical.em True).elim (fun _ => Found.Pnp86.s2drm) (fun _ => Found.Pnp86.s2drm)
