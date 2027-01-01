import { defineConfig, globalIgnores } from "eslint/config";

import eslintConfigIamnapo from "eslint-config-iamnapo";

const config = defineConfig([
	{ files: [eslintConfigIamnapo.filePatterns.typescript], extends: [eslintConfigIamnapo.configs.typescript] },
	{ rules: { "unicorn/no-thenable": "off", "unicorn/prefer-number-is-safe-integer": "off" } },
	globalIgnores(["distribution"]),
]);

export default config;
