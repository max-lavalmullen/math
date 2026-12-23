import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r000100000 : BernAllVtxCert := (.splitP (.splitQ (.vertex 2147483647) (.splitZ (.vertex 2147483647) (.vertex 4294967295))) (.splitQ (.splitZ (.vertex 2147483647) (.vertex 4294967295)) (.splitZ (.vertex 2147483647) (.vertex 4294967295))))
theorem AllVertexPart_r000100000 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000100000 _ (by decide +kernel)
#print axioms AllVertexPart_r000100000
private def cert_AllVertexPart_r000100001 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 2147483647) (.vertex 4294967295)) (.splitZ (.vertex 2147483647) (.vertex 4294967295))) (.splitQ (.splitZ (.vertex 2147483647) (.vertex 4294967295)) (.vertex 4294967295)))
theorem AllVertexPart_r000100001 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000100001 _ (by decide +kernel)
#print axioms AllVertexPart_r000100001
private def cert_AllVertexPart_r00010001 : BernAllVtxCert := (.vertex 4294967295)
theorem AllVertexPart_r00010001 : eq4AllCover ⟨⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨0,70368744177664⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r00010001 _ (by decide +kernel)
#print axioms AllVertexPart_r00010001
end FourBernoulliIntervals
