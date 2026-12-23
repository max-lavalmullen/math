import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r001101 : BernAllVtxCert := (.splitQ (.splitZ (.splitE (.splitP .sym (.vertex 3212834815)) (.splitP .sym (.vertex 3212834815))) (.splitE (.splitP .sym .sym) (.vertex 3145725951))) .sym)
theorem AllVertexPart_r001101 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r001101 _ (by decide +kernel)
#print axioms AllVertexPart_r001101
private def cert_AllVertexPart_r00111 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 3221225471) (.splitE (.vertex 3145725951) (.vertex 3145727999))) .sym))
theorem AllVertexPart_r00111 : eq4AllCover ⟨⟨70368744177664,140737488355328⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00111 _ (by decide +kernel)
#print axioms AllVertexPart_r00111
end FourBernoulliIntervals
